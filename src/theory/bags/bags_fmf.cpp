/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Finite model finding for bags.
 */

#include "theory/bags/bags_fmf.h"

#include <algorithm>

#include "expr/emptybag.h"
#include "expr/node_algorithm.h"
#include "expr/skolem_manager.h"
#include "options/bags_options.h"
#include "smt/env.h"
#include "theory/bags/inference_manager.h"
#include "theory/inference_id.h"
#include "theory/trust_substitutions.h"
#include "util/rational.h"

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace bags {

BagsFmf::BagsFmf(Env& env, Valuation valuation, InferenceManager& im)
    : EnvObj(env),
      d_valuation(valuation),
      d_im(im),
      d_inputTables(userContext()),
      d_lemmas(userContext())
{
}

BagsFmf::~BagsFmf() {}

void BagsFmf::preRegisterTable(TNode n)
{
  // a bag variable of the input; skolems have kind SKOLEM
  if (n.getKind() == Kind::VARIABLE && n.getType().isBag())
  {
    Trace("bags-fmf") << "BagsFmf: table " << n << std::endl;
    d_inputTables.insert(n);
  }
}

void BagsFmf::presolve(DecisionManager* dm)
{
  d_tables.clear();
  d_writtenOut.clear();
  d_currentSize.clear();
  d_termRows.clear();
  d_tableSet.clear();
  d_termTables.clear();
  d_sumStrategy.reset();
  d_inBoundStrategy.reset();
  d_inBound = Node::null();
  // the tables that preprocessing has not solved, in a fixed order
  SubstitutionMap& tls = d_env.getTopLevelSubstitutions().get();
  for (const Node& t : d_inputTables)
  {
    if (tls.apply(t) == t)
    {
      d_tables.push_back(t);
    }
  }
  std::sort(d_tables.begin(), d_tables.end());
  d_tableSet.insert(d_tables.begin(), d_tables.end());
  if (d_tables.empty())
  {
    return;
  }
  NodeManager* nm = nodeManager();
  int64_t maxSize = options().bags.bagsFmfMax;
  if (maxSize >= 0)
  {
    SkolemManager* sm = nm->getSkolemManager();
    d_inBound = sm->mkInternalSkolemFunction(
        InternalSkolemId::BAGS_FMF_IN_BOUND, nm->booleanType());
    d_inBoundStrategy.reset(new DecisionStrategySingleton(
        d_env, "bags_fmf_in_bound", d_inBound, d_valuation));
    dm->registerStrategy(DecisionManager::STRAT_BAGS_SUM_SIZES,
                         d_inBoundStrategy.get(),
                         DecisionManager::STRAT_SCOPE_LOCAL_SOLVE);
  }
  // the measure: the largest size, a fresh m with (<= s m) for each size s,
  // or with --bags-fmf-sum the sum of the sizes
  int64_t maxBound = maxSize;
  if (options().bags.bagsFmfSum)
  {
    std::vector<Node> sizes;
    for (const Node& t : d_tables)
    {
      sizes.push_back(getSize(t));
    }
    d_measure = sizes.size() == 1 ? sizes[0] : nm->mkNode(Kind::ADD, sizes);
    maxBound =
        maxSize >= 0 ? maxSize * static_cast<int64_t>(d_tables.size()) : -1;
  }
  else
  {
    d_measure = nm->getSkolemManager()->mkInternalSkolemFunction(
        InternalSkolemId::BAGS_FMF_MAX, nm->integerType());
  }
  d_sumStrategy.reset(new SizeDecisionStrategy(
      d_env, d_valuation, d_measure, maxBound, d_inBound));
  dm->registerStrategy(DecisionManager::STRAT_BAGS_SUM_SIZES,
                       d_sumStrategy.get(),
                       DecisionManager::STRAT_SCOPE_LOCAL_SOLVE);
  Trace("bags-fmf") << "BagsFmf: " << d_tables.size() << " tables, measure "
                    << d_measure << std::endl;
}

bool BagsFmf::isOutOfBound() const
{
  bool value;
  return !d_inBound.isNull() && d_valuation.hasSatValue(d_inBound, value)
         && !value;
}

bool BagsFmf::isWrittenOut(const Node& n) const
{
  return d_writtenOut.find(n) != d_writtenOut.end();
}

bool BagsFmf::isSkipped(const Node& n)
{
  if (d_tables.empty())
  {
    return false;
  }
  if (isWrittenOut(n))
  {
    return true;
  }
  auto it = d_termRows.find(n);
  if (it == d_termRows.end())
  {
    std::vector<Node>& rows = d_termRows[n];
    std::unordered_set<TNode> visited;
    std::vector<TNode> visit{n};
    while (!visit.empty())
    {
      TNode cur = visit.back();
      visit.pop_back();
      if (!visited.insert(cur).second)
      {
        continue;
      }
      if (d_rowOf.find(cur) != d_rowOf.end())
      {
        rows.push_back(cur);
        continue;
      }
      visit.insert(visit.end(), cur.begin(), cur.end());
    }
    it = d_termRows.find(n);
  }
  for (const Node& r : it->second)
  {
    const std::pair<Node, size_t>& ti = d_rowOf[r];
    auto its = d_currentSize.find(ti.first);
    if (its == d_currentSize.end()
        || its->second < static_cast<int64_t>(ti.second))
    {
      return true;
    }
  }
  return false;
}

void BagsFmf::check(const std::vector<Node>& terms)
{
  d_writtenOut.clear();
  d_currentSize.clear();
  if (d_tables.empty())
  {
    return;
  }
  NodeManager* nm = nodeManager();
  int64_t maxSize = options().bags.bagsFmfMax;
  for (const Node& t : d_tables)
  {
    Node s = getSize(t);
    // (>= s 0)
    addLemma(nm->mkNode(Kind::GEQ, s, nm->mkConstInt(Rational(0))),
             InferenceId::BAGS_FMF_SIZE);
    if (!options().bags.bagsFmfSum)
    {
      // (<= s m)
      addLemma(nm->mkNode(Kind::LEQ, s, d_measure), InferenceId::BAGS_FMF_SIZE);
    }
    if (!d_inBound.isNull())
    {
      // (=> b (<= s N))
      Node cap = nm->mkNode(Kind::LEQ, s, nm->mkConstInt(Rational(maxSize)));
      addLemma(nm->mkNode(Kind::IMPLIES, d_inBound, cap),
               InferenceId::BAGS_FMF_CAP);
    }
  }
  // the current bound on the measure
  unsigned bound = 0;
  if (!d_sumStrategy->getAssertedLiteralIndex(bound))
  {
    Trace("bags-fmf") << "BagsFmf: no bound asserted" << std::endl;
    return;
  }
  size_t maxK = bound;
  if (maxSize >= 0 && maxK > static_cast<size_t>(maxSize))
  {
    maxK = static_cast<size_t>(maxSize);
  }
  Trace("bags-fmf") << "BagsFmf: bound " << bound << ", sizes up to " << maxK
                    << std::endl;
  for (const Node& t : d_tables)
  {
    Node s = getSize(t);
    // (=> (<= s k) (or (= s 0) ... (= s k)))
    std::vector<Node> cases;
    for (size_t k = 0; k <= maxK; k++)
    {
      Node sk = s.eqNode(nm->mkConstInt(Rational(k)));
      cases.push_back(sk);
      // (=> (= s k) (= T shape_k))
      addLemma(nm->mkNode(Kind::IMPLIES, sk, t.eqNode(getShape(t, k))),
               InferenceId::BAGS_FMF_SHAPE);
    }
    Node le = nm->mkNode(Kind::LEQ, s, nm->mkConstInt(Rational(maxK)));
    Node split = cases.size() == 1 ? cases[0] : nm->mkNode(Kind::OR, cases);
    addLemma(nm->mkNode(Kind::IMPLIES, le, split), InferenceId::BAGS_FMF_SIZE);
  }
  if (!options().bags.bagsFmfUnfold)
  {
    for (const Node& t : d_tables)
    {
      d_currentSize[t] = getAssertedSize(t, maxK);
    }
    return;
  }
  // write out each term over tables of known sizes
  std::map<Node, int64_t> sizeOf;
  for (const Node& t : d_tables)
  {
    sizeOf[t] = getAssertedSize(t, maxK);
    d_currentSize[t] = sizeOf[t];
  }
  if (TraceIsOn("bags-fmf-sizes"))
  {
    std::stringstream ss;
    for (const Node& t : d_tables)
    {
      ss << " " << sizeOf[t];
    }
    Trace("bags-fmf-sizes") << "BagsFmf: sizes" << ss.str() << std::endl;
  }
  for (const Node& n : terms)
  {
    if (!isUnfoldable(n))
    {
      continue;
    }
    const std::vector<Node>& tables = getTables(n);
    if (tables.empty())
    {
      continue;
    }
    std::vector<Node> shapes;
    std::vector<Node> eqs;
    bool known = true;
    for (const Node& t : tables)
    {
      int64_t k = sizeOf[t];
      if (k < 0)
      {
        known = false;
        break;
      }
      Node shape = getShape(t, static_cast<size_t>(k));
      shapes.push_back(shape);
      eqs.push_back(t.eqNode(shape));
    }
    if (!known)
    {
      continue;
    }
    Node sn = n.substitute(
        tables.begin(), tables.end(), shapes.begin(), shapes.end());
    Node rn = rewrite(sn);
    if (rn == n)
    {
      continue;
    }
    Node exp = eqs.size() == 1 ? eqs[0] : nm->mkNode(Kind::AND, eqs);
    // (=> (= T shape) (= n rn)), valid: rn is n over the shape, rewritten
    if (!addLemma(nm->mkNode(Kind::IMPLIES, exp, n.eqNode(rn)),
                  InferenceId::BAGS_FMF_UNFOLD))
    {
      // sent in an earlier round, and its premise holds: (= n rn) does too
      d_writtenOut.insert(n);
    }
  }
}

Node BagsFmf::getSize(const Node& t)
{
  NodeManager* nm = nodeManager();
  return nm->getSkolemManager()->mkInternalSkolemFunction(
      InternalSkolemId::BAGS_FMF_SIZE, nm->integerType(), {t});
}

Node BagsFmf::getRow(const Node& t, size_t i)
{
  NodeManager* nm = nodeManager();
  Node row = nm->getSkolemManager()->mkInternalSkolemFunction(
      InternalSkolemId::BAGS_FMF_ROW,
      t.getType().getBagElementType(),
      {t, nm->mkConstInt(Rational(i))});
  d_rowOf.emplace(row, std::make_pair(t, i));
  return row;
}

Node BagsFmf::getShape(const Node& t, size_t k)
{
  NodeManager* nm = nodeManager();
  TypeNode tn = t.getType();
  if (k == 0)
  {
    return nm->mkConst(EmptyBag(tn));
  }
  Node one = nm->mkConstInt(Rational(1));
  Node shape;
  for (size_t i = k; i >= 1; i--)
  {
    Node row = nm->mkNode(Kind::BAG_MAKE, getRow(t, i), one);
    shape =
        shape.isNull() ? row : nm->mkNode(Kind::BAG_UNION_DISJOINT, row, shape);
  }
  return shape;
}

const std::vector<Node>& BagsFmf::getTables(const Node& n)
{
  auto it = d_termTables.find(n);
  if (it != d_termTables.end())
  {
    return it->second;
  }
  std::vector<Node>& tables = d_termTables[n];
  std::unordered_set<TNode> visited;
  std::vector<TNode> visit{n};
  while (!visit.empty())
  {
    TNode cur = visit.back();
    visit.pop_back();
    if (!visited.insert(cur).second)
    {
      continue;
    }
    if (d_tableSet.find(cur) != d_tableSet.end())
    {
      tables.push_back(cur);
      continue;
    }
    visit.insert(visit.end(), cur.begin(), cur.end());
  }
  std::sort(tables.begin(), tables.end());
  return tables;
}

int64_t BagsFmf::getAssertedSize(const Node& t, size_t maxSize)
{
  NodeManager* nm = nodeManager();
  Node s = getSize(t);
  for (size_t k = 0; k <= maxSize; k++)
  {
    Node sk = rewrite(s.eqNode(nm->mkConstInt(Rational(k))));
    bool value;
    if (d_valuation.hasSatValue(sk, value) && value)
    {
      return static_cast<int64_t>(k);
    }
  }
  return -1;
}

bool BagsFmf::isUnfoldable(const Node& n) const
{
  if (n.isVar() || n.isConst())
  {
    return false;
  }
  switch (n.getKind())
  {
    // the shapes themselves
    case Kind::BAG_MAKE:
    case Kind::BAG_UNION_DISJOINT:
    // the bag solver makes a count term for each element it meets, and
    // reads the counts of a shape itself: writing them out too would make
    // more elements, and so more count terms
    case Kind::BAG_COUNT:
    case Kind::BAG_MEMBER: return false;
    case Kind::BAG_FOLD:
    case Kind::BAG_CARD: return true;
    default: return n.getType().isBag();
  }
}

bool BagsFmf::addLemma(const Node& lem, InferenceId id)
{
  if (d_lemmas.find(lem) != d_lemmas.end())
  {
    return false;
  }
  d_lemmas.insert(lem);
  Trace("bags-fmf") << "BagsFmf: lemma " << id << " " << lem << std::endl;
  d_im.addPendingLemma(lem, id);
  return true;
}

BagsFmf::SizeDecisionStrategy::SizeDecisionStrategy(
    Env& env, Valuation valuation, Node measure, int64_t maxBound, Node inBound)
    : DecisionStrategyFmf(env, valuation),
      d_measure(measure),
      d_maxBound(maxBound),
      d_inBound(inBound)
{
}

Node BagsFmf::SizeDecisionStrategy::getNextDecisionRequest()
{
  bool value;
  if (!d_inBound.isNull() && d_valuation.hasSatValue(d_inBound, value)
      && !value)
  {
    return Node::null();
  }
  return DecisionStrategyFmf::getNextDecisionRequest();
}

Node BagsFmf::SizeDecisionStrategy::mkLiteral(unsigned i)
{
  if (d_maxBound >= 0 && static_cast<int64_t>(i) > d_maxBound)
  {
    return Node::null();
  }
  NodeManager* nm = nodeManager();
  return nm->mkNode(Kind::LEQ, d_measure, nm->mkConstInt(Rational(i)));
}

std::string BagsFmf::SizeDecisionStrategy::identify() const
{
  return "bags_size";
}

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

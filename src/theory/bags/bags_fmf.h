/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Finite model finding for bags: bounds the sizes of the bag variables of the
 * input (tables) and writes the bag terms over them out at each size.
 */

#include "cvc5_private.h"

#ifndef CVC5__THEORY__BAGS__BAGS_FMF_H
#define CVC5__THEORY__BAGS__BAGS_FMF_H

#include <map>
#include <memory>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "context/cdhashset.h"
#include "expr/node.h"
#include "smt/env_obj.h"
#include "theory/decision_manager.h"
#include "theory/decision_strategy.h"
#include "theory/inference_id.h"
#include "theory/valuation.h"

namespace cvc5::internal {
namespace theory {
namespace bags {

class InferenceManager;

/**
 * Finite model finding for bags, enabled by --bags-fmf. It looks for models
 * whose tables, the bag variables of the input, are small, smallest first.
 * For example, for
 *   (declare-const T (Bag (Tuple Int Int)))
 *   (assert (not (= (bag.fold f 0 T) (bag.fold f 0 (bag.filter p T)))))
 * it has a size s and rows r1, r2, ... for T, and the lemmas
 *   (>= s 0)
 *   (=> (<= s 1) (or (= s 0) (= s 1)))
 *   (=> (= s 0) (= T (as bag.empty (Bag (Tuple Int Int)))))
 *   (=> (= s 1) (= T (bag r1 1)))
 * and it decides (<= s 0), then (<= s 1), and so on, as the first decisions
 * of the SAT solver, like --strings-fmf decides bounds on the sum of the
 * lengths of string variables. With two tables it bounds the larger size (or
 * with --bags-fmf-sum their sum). The size lemmas preserve satisfiability: s
 * and the rows are fresh.
 *
 * Once (= s 1) holds, each bag term over T is written out over the row r1,
 * by the rewriter:
 *   (=> (= T (bag r1 1))
 *       (= (bag.fold f 0 (bag.filter p T)) (ite (p r1) (f r1 0) 0)))
 * a valid lemma, with which the bag solver need not reason about the term.
 *
 * With --bags-fmf-max=N, a table has at most N elements: a fresh literal b is
 * decided first, with the lemmas (=> b (<= s N)). b is false only when no
 * model has tables of at most N elements. Then no more sizes are decided and
 * the bag solver goes on without bounds, so that it may still prove unsat; or,
 * with --bags-fmf-give-up, it gives up and the answer is unknown, never sat.
 * An unsat answer is a proof in every mode: the bounds are decisions, not
 * assertions. Without --bags-fmf-max, the sizes go up forever, as with
 * --strings-fmf: an unsat problem whose conflicts depend on the sizes is never
 * answered.
 */
class BagsFmf : protected EnvObj
{
  using NodeSet = context::CDHashSet<Node>;

 public:
  BagsFmf(Env& env, Valuation valuation, InferenceManager& im);
  ~BagsFmf();
  /**
   * Registers n as a table if it is a bag variable of the input, not a
   * skolem. Called on the terms of the input during preprocessing.
   */
  void preRegisterTable(TNode n);
  /**
   * Makes the decision strategies of this check-sat call and registers them
   * to dm, for the tables that preprocessing has not solved.
   */
  void presolve(DecisionManager* dm);
  /**
   * The full-effort step: adds the size, shape and unfolding lemmas of the
   * current bound as pending lemmas of the inference manager. The terms are
   * those of the equality engine of the bag solver.
   */
  void check(const std::vector<Node>& terms);
  /**
   * Whether the bound of --bags-fmf-max is exceeded: its literal is false.
   * With --bags-fmf-give-up the bag solver then gives up.
   */
  bool isOutOfBound() const;
  /**
   * Whether n is equal to its form written out over the current sizes of its
   * tables: the last check found the sizes asserted and the unfolding lemma
   * of n sent in an earlier round, so its conclusion holds. The bag solver
   * then skips the rules of n: the form has the tables replaced by their
   * rows, and everything about n comes from it. For example, once
   * (= (table.product A B) (bag (tuple a1 b1) 1)) holds for A = (bag a1 1)
   * and B = (bag b1 1), the product rules for (table.product A B) only add
   * elements. (The form itself need not be a term of the equality engine:
   * preprocessing removes its ite terms.)
   */
  bool isWrittenOut(const Node& n) const;
  /**
   * Whether the bag solver skips the rules of n: n is written out, or it has
   * a row of a table beyond the current size of that table. Such terms come
   * from the lemmas of other sizes, whose premises are false: for example,
   * (bag.union_disjoint (bag r1 1) (bag r2 1)) when the table of r2 has one
   * element. Their rules only add elements and splits.
   */
  bool isSkipped(const Node& n);

 private:
  /**
   * Decides (<= M i) for i = 0, 1, 2, ..., the first one not false, where the
   * measure M is the largest size of a table, a fresh m with (<= s m) for each
   * size s (sqleq's levels: at level i each table has at most i rows), or with
   * --bags-fmf-sum the sum of the sizes. With --bags-fmf-max=N it stops at N
   * (n * N for the sum of n sizes), and it decides nothing once the literal of
   * --bags-fmf-max is false.
   */
  class SizeDecisionStrategy : public DecisionStrategyFmf
  {
   public:
    SizeDecisionStrategy(Env& env,
                         Valuation valuation,
                         Node measure,
                         int64_t maxBound,
                         Node inBound);
    Node getNextDecisionRequest() override;
    Node mkLiteral(unsigned i) override;
    std::string identify() const override;

   private:
    /** The measure M */
    Node d_measure;
    /** The largest bound, or -1 for none */
    int64_t d_maxBound;
    /** The literal of --bags-fmf-max, null without it */
    Node d_inBound;
  };
  /** The size of table t, a fresh integer */
  Node getSize(const Node& t);
  /** The row i of table t (from 1), a fresh element */
  Node getRow(const Node& t, size_t i);
  /** (bag.union_disjoint (bag r1 1) ... (bag rk 1)), or bag.empty for k = 0 */
  Node getShape(const Node& t, size_t k);
  /** The tables that occur in n, under lambdas too, cached */
  const std::vector<Node>& getTables(const Node& n);
  /**
   * The size k <= maxSize that table t has in the current SAT context, where
   * (= s k) is asserted, or -1 if there is none.
   */
  int64_t getAssertedSize(const Node& t, size_t maxSize);
  /** Whether n is a term this class writes out, when it has tables */
  bool isUnfoldable(const Node& n) const;
  /** Adds lem as a pending lemma, if not added before; returns whether new */
  bool addLemma(const Node& lem, InferenceId id);

  /** The valuation of the bag solver */
  Valuation d_valuation;
  /** The inference manager of the bag solver */
  InferenceManager& d_im;
  /** The terms written out, see isWrittenOut */
  std::unordered_set<Node> d_writtenOut;
  /** The table and index of each row */
  std::unordered_map<Node, std::pair<Node, size_t>> d_rowOf;
  /** The rows in each term, cached */
  std::unordered_map<Node, std::vector<Node>> d_termRows;
  /** The size of each table asserted at the last check, or -1 */
  std::unordered_map<Node, int64_t> d_currentSize;
  /** The bag variables of the input (user-context dependent) */
  NodeSet d_inputTables;
  /** The tables of this check-sat call, those preprocessing did not solve */
  std::vector<Node> d_tables;
  /** The same as a set */
  std::unordered_set<Node> d_tableSet;
  /** The tables of each term, see getTables */
  std::unordered_map<Node, std::vector<Node>> d_termTables;
  /** The measure of the sizes, see SizeDecisionStrategy */
  Node d_measure;
  /** The strategy on the measure */
  std::unique_ptr<SizeDecisionStrategy> d_sumStrategy;
  /** The strategy that decides the literal of --bags-fmf-max */
  std::unique_ptr<DecisionStrategySingleton> d_inBoundStrategy;
  /** The literal of --bags-fmf-max, null without it */
  Node d_inBound;
  /** The lemmas added so far (user-context dependent) */
  NodeSet d_lemmas;
};

}  // namespace bags
}  // namespace theory
}  // namespace cvc5::internal

#endif /* CVC5__THEORY__BAGS__BAGS_FMF_H */

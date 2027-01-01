; REQUIRES: unrestricted-mode
; FILTER_JOIN_TRANSITIVE gives the disjunction to column 0 too, FILTER_INTO_SETOF
; moves it to the rows of X, and FILTER_SPLIT_CLOSED makes a union of two filters
; of X from it. The rule did not see the condition in that union and added it
; again, and the rewriter went round.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int)))
(declare-const R (Bag (Tuple Int Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (and (= ((_ tuple.select 0) t) ((_ tuple.select 1) t))
           (or (> ((_ tuple.select 1) t) 1) (> a 3))))
    (table.product
      (bag.setof X)
      (bag.inter_min
        (bag.filter
          (lambda ((x (Tuple Int))) (>= (bag.count (tuple a 0 1) R) 1))
          X)
        Z))))))
(check-sat)

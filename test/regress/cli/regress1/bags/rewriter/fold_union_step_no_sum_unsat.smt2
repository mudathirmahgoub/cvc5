; REQUIRES: unrestricted-mode
; As fold_union_step_no_sum, with the assertion that the fold is not 5: the answer
; was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(declare-const B (Bag (Tuple Int)))
(assert (= A (bag (tuple 1) 1)))
(assert (= B (bag (tuple 2) 1)))
(assert (not (= (nullable.some 5)
  (bag.fold
    (lambda ((t (Tuple Int)) (s (Nullable Int)))
      (ite (nullable.is_null s)
        (nullable.some ((_ tuple.select 0) t))
        (nullable.some 5)))
    (as nullable.null (Nullable Int))
    (bag.union_disjoint A B)))))
(check-sat)

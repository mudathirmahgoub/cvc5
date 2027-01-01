; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; FOLD_UNION_COMBINE: a step that gives 5 for every row after the first is no sum.
; It was taken for one, as it was only tried on 2 and 3, with the sum 5. The fold
; was then 1 + 2, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(declare-const B (Bag (Tuple Int)))
(assert (= A (bag (tuple 1) 1)))
(assert (= B (bag (tuple 2) 1)))
(assert (= (nullable.some 5)
  (bag.fold
    (lambda ((t (Tuple Int)) (s (Nullable Int)))
      (ite (nullable.is_null s)
        (nullable.some ((_ tuple.select 0) t))
        (nullable.some 5)))
    (as nullable.null (Nullable Int))
    (bag.union_disjoint A B))))
(check-sat)

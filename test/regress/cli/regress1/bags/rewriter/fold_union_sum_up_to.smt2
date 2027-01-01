; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; FOLD_UNION_COMBINE over a sum that stops at 3: its argument reads the sum itself,
; so the sum over A and B is not the sum of theirs. It was taken for it, which gave
; 6, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(declare-const B (Bag (Tuple Int)))
(assert (= A (bag (tuple 3) 1)))
(assert (= B (bag (tuple 3) 1)))
(assert (= (nullable.some 3)
  (bag.fold
    (lambda ((t (Tuple Int)) (s (Nullable Int)))
      (let ((v (ite (= s (nullable.some 3))
                 (as nullable.null (Nullable Int))
                 (nullable.some ((_ tuple.select 0) t)))))
        (ite (nullable.is_null v) s
          (ite (nullable.is_null s) v
            (nullable.some (+ (nullable.val v) (nullable.val s)))))))
    (as nullable.null (Nullable Int))
    (bag.union_disjoint A B))))
(check-sat)

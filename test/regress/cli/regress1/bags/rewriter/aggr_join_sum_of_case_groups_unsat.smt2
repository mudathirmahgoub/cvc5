; REQUIRES: unrestricted-mode
; As aggr_join_sum_of_case_groups, with the assertion that the sum is not 4: the
; answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const x (Bag (Tuple Int Int)))
(declare-const y (Bag (Tuple Int Int)))
(define-fun f ((t (Tuple Int Int Int Int)) (s (Tuple Int (Nullable Int)))) (Tuple Int (Nullable Int))
  (let ((v (ite (= ((_ tuple.select 3) t) 1) 1 0)) (c ((_ tuple.select 1) s)))
    (tuple ((_ tuple.select 0) t)
      (ite (nullable.is_null c)
        (nullable.some v)
        (nullable.some (+ v (nullable.val c)))))))
(assert (= x (bag.union_disjoint (bag (tuple 1 5) 1) (bag (tuple 1 6) 1))))
(assert (= y (bag.union_disjoint (bag (tuple 5 1) 2) (bag (tuple 6 1) 2))))
(assert (not (= (bag (tuple 1 (nullable.some 4)) 1)
  ((_ table.aggr 0) f (tuple 0 (as nullable.null (Nullable Int)))
    (bag.filter
      (lambda ((t (Tuple Int Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product x y))))))
(check-sat)

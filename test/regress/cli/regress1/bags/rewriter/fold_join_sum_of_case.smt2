; REQUIRES: unrestricted-mode
; As aggr_join_sum_of_case_groups, for FOLD_OVER_JOIN:
;   SELECT SUM(CASE WHEN y.b = 1 THEN 1 ELSE 0 END) FROM x JOIN y ON x.a = y.a
; The answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const x (Bag (Tuple Int)))
(declare-const y (Bag (Tuple Int Int)))
(assert (= x (bag.union_disjoint (bag (tuple 5) 1) (bag (tuple 6) 1))))
(assert (= y (bag.union_disjoint (bag (tuple 5 1) 2) (bag (tuple 6 1) 2))))
(assert (= (tuple (nullable.some 4))
  (bag.fold
    (lambda ((t (Tuple Int Int Int)) (s (Tuple (Nullable Int))))
      (let ((v (ite (= ((_ tuple.select 2) t) 1) 1 0)) (c ((_ tuple.select 0) s)))
        (tuple (ite (nullable.is_null c)
          (nullable.some v)
          (nullable.some (+ v (nullable.val c)))))))
    (tuple (as nullable.null (Nullable Int)))
    (bag.filter
      (lambda ((t (Tuple Int Int Int)))
        (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
      (table.product x y)))))
(check-sat)

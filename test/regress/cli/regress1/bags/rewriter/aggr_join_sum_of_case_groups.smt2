; REQUIRES: unrestricted-mode
; AGGREGATE_OVER_JOIN over a sum of a CASE, for a k with two values of a,
;   SELECT x.k, SUM(CASE WHEN y.b = 1 THEN 1 ELSE 0 END)
;   FROM x JOIN y ON x.a = y.a GROUP BY x.k
; The step that adds the sum of the second a to that of the first still read y.b
; off a row of the join, which the new step does not have: the sum 4 was not
; found, and the answer was unsat.
; EXPECT: sat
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
(assert (= (bag (tuple 1 (nullable.some 4)) 1)
  ((_ table.aggr 0) f (tuple 0 (as nullable.null (Nullable Int)))
    (bag.filter
      (lambda ((t (Tuple Int Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product x y)))))
(check-sat)

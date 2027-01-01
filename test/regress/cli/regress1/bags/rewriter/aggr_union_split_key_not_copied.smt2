; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; AGGREGATE_UNION_SPLIT over a union of parts with the same keys, where the output
; leaves the key out,
;   SELECT COUNT(*) FROM (SELECT a FROM A UNION ALL SELECT a FROM A) GROUP BY a
; The parts are joined on the copies of the keys. Without one every group joined
; every group: four rows instead of two, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(assert (= A (bag.union_disjoint (bag (tuple 1) 1) (bag (tuple 2) 1))))
(assert (= (bag (tuple (nullable.some 2)) 2)
  ((_ table.aggr 0)
    (lambda ((t (Tuple Int)) (s (Tuple (Nullable Int))))
      (tuple (nullable.some (+ (nullable.val ((_ tuple.select 0) s)) 1))))
    (tuple (nullable.some 0))
    (bag.union_disjoint A A))))
(check-sat)

; REQUIRES: unrestricted-mode
; The same count, joined in the two orders,
;   SELECT x.a, y.c, COUNT(DISTINCT x.b) FROM X x JOIN Y y ON x.b = y.b
;   GROUP BY x.a, y.c
; X and Y are sets here, whose rows are all told apart by the columns that the join
; and the groups read. AGGREGATE_OVER_JOIN had nothing to group before the join, its
; two inner aggregates were maps, and the rules for maps gave the first aggregate
; back, without end.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (distinct
    ((_ table.aggr 0 1)
      (lambda ((t (Tuple Int Int Int)) (s (Tuple Int Int Int)))
        (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)
               (+ ((_ tuple.select 2) s) 1)))
      (tuple 0 0 0)
      (bag.setof
        (bag.map
          (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 0) t) ((_ tuple.select 3) t) ((_ tuple.select 1) t)))
          (bag.filter
            (lambda ((t (Tuple Int Int Int Int))) (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
            (table.product X Y)))))
    ((_ table.aggr 0 1)
      (lambda ((t (Tuple Int Int Int)) (s (Tuple Int Int Int)))
        (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)
               (+ ((_ tuple.select 2) s) 1)))
      (tuple 0 0 0)
      (bag.setof
        (bag.map
          (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 2) t) ((_ tuple.select 1) t) ((_ tuple.select 0) t)))
          (bag.filter
            (lambda ((t (Tuple Int Int Int Int))) (= ((_ tuple.select 0) t) ((_ tuple.select 3) t)))
            (table.product Y X)))))))
(check-sat)

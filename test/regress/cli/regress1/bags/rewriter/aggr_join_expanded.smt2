; REQUIRES: unrestricted-mode
; The largest (ite (= qty 3) 1 0) over the items of each region's orders.
; AGGREGATE_OVER_JOIN groups Items first, and preprocessing expands that inner
; table.aggr into a fold over table.group. The rule did not see that Items were
; grouped already, and grouped them again and again.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Items (Bag (Tuple Int Int)))
(declare-const Orders (Bag (Tuple Int Int)))
(assert (= 0 (bag.count (tuple 1 (nullable.some 1))
  ((_ table.aggr 3)
    (lambda ((t (Tuple Int Int Int Int)) (acc (Tuple Int (Nullable Int))))
      (let ((v (ite (= ((_ tuple.select 1) t) 3) (nullable.some 1) (nullable.some 0)))
            (m ((_ tuple.select 1) acc)))
        (tuple ((_ tuple.select 3) t)
               (ite (= (as nullable.null (Nullable Int)) m)
                    v
                    (ite (>= (nullable.val m) (nullable.val v)) m v)))))
    (tuple 0 (as nullable.null (Nullable Int)))
    (bag.filter
      (lambda ((t (Tuple Int Int Int Int)))
        (= ((_ tuple.select 0) t) ((_ tuple.select 2) t)))
      (table.product Items Orders))))))
(check-sat)

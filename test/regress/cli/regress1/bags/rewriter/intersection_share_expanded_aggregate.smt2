; REQUIRES: unrestricted-mode
; Preprocessing expands the table.aggr over X into a fold over table.group, but
; not the same aggregate in the condition of a filter. The two then looked
; different, and INTERSECTION_SHARE_CONDITIONS added "is in the aggregate" again
; and again to a side that is part of it, until the preprocessor crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= X
  (bag.filter
    (lambda ((t (Tuple Int)))
      (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t))
            (bag.difference_subtract
              ((_ table.aggr 0)
                (lambda ((x (Tuple Int)) (acc (Tuple Int Int)))
                  (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) acc) 1)))
                (tuple 0 0) X)
              Y))
          1))
    (bag.inter_min X
      ((_ table.aggr 0)
        (lambda ((y (Tuple Int Int)) (acc (Tuple Int))) (tuple ((_ tuple.select 0) y)))
        (tuple 0) Y)))))
(check-sat)

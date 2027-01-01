; REQUIRES: unrestricted-mode
; The rows of X grouped by their column are in the group table of X, filtered or
; not. INTERSECTION_SHARE_CONDITIONS did not see that for a filter that
; FILTER_AGGREGATE had moved into X, and added the condition again and again.
; EXPECT: sat
; DISABLE-TESTER: model
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= (as bag.empty (Bag (Tuple Int)))
  (bag.filter
    (lambda ((t (Tuple Int)))
      (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t))
            ((_ table.aggr 0)
              (lambda ((x (Tuple Int)) (acc (Tuple Int Int)))
                (tuple ((_ tuple.select 0) x)
                       (+ ((_ tuple.select 1) acc) ((_ tuple.select 0) x))))
              (tuple 0 0) X))
          1))
    (bag.filter
      (lambda ((t (Tuple Int)))
        (and (> a 3) (>= (bag.count (tuple ((_ tuple.select 0) t)) X) 1)))
      ((_ table.aggr 1)
        (lambda ((y (Tuple Int Int)) (acc (Tuple Int))) (tuple ((_ tuple.select 1) y)))
        (tuple 0) Y)))))
(check-sat)

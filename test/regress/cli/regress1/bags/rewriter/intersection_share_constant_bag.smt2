; REQUIRES: unrestricted-mode
; "(t.0, t.0) is in a bag of one row" is a membership in a bag that reads no
; table. INTERSECTION_SHARE_CONDITIONS gave it to the aggregate again and again,
; each time as one more intersection with the bag of one row.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= X
  (bag.inter_min
    (bag.filter
      (lambda ((t (Tuple Int)))
        (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t))
              (bag (tuple 0 0) 1))
            1))
      X)
    ((_ table.aggr 0)
      (lambda ((x (Tuple Int)) (acc (Tuple Int))) (tuple ((_ tuple.select 0) x)))
      (tuple 0)
      (bag.map (lambda ((y (Tuple Int Int))) (tuple ((_ tuple.select 1) y))) Y)))))
(check-sat)

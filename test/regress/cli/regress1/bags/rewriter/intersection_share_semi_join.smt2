; REQUIRES: unrestricted-mode
; SEMI_TO_INTERSECTION turns "column 1 of the row is in Y" into an intersection
; of Y with column 1 of X. INTERSECTION_SHARE_CONDITIONS then gave Y the other
; condition on the row again and again, as Y never showed it as a filter.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(assert (= (as bag.empty (Bag (Tuple Int)))
  (bag.setof
    (bag.map (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 1) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int)))
          (and (>= (bag.count (tuple ((_ tuple.select 1) t)) Y) 1)
               (>= (bag.count (tuple ((_ tuple.select 1) t) ((_ tuple.select 1) t)) X) 1)))
        X)))))
(check-sat)

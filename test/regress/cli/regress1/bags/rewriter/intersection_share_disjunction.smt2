; REQUIRES: unrestricted-mode
; FILTER_SPLIT_CLOSED splits a filter by "t.1 > 1 or t is in U" into the rows
; that are in U, which SEMI_TO_INTERSECTION turns into an intersection, and the
; rest. INTERSECTION_SHARE_CONDITIONS gave the sides of that one the disjunction
; again, and so on, until the preprocessor crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const U (Bag (Tuple Int Int Int)))
(declare-const V (Bag (Tuple Int Int Int)))
(assert (= X
  (bag.setof
    (bag.map
      (lambda ((t (Tuple Int Int Int)))
        (tuple ((_ tuple.select 2) t) ((_ tuple.select 1) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int Int)))
          (and (or (> ((_ tuple.select 1) t) 1) (>= (bag.count t U) 1))
               (>= ((_ tuple.select 0) t) 1)
               (>= (bag.count t V) 1)))
        (table.product Y X))))))
(check-sat)

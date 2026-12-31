; REQUIRES: unrestricted-mode
; The map reads only column 0 of X. SEMI_TO_INTERSECTION turns its filter by
; "(t.0, t.0) is in X" into an intersection with X, and
; INTERSECTION_SHARE_CONDITIONS gave the sides of that one the condition again,
; and so on, until the preprocessor crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.inter_min
    (bag.setof
      (bag.map
        (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t) 5)) X))
    (bag.filter
      (lambda ((t (Tuple Int Int)))
        (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t)) X) 1))
      Z)))))
(check-sat)

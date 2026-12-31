; REQUIRES: unrestricted-mode
; Both sides of the intersection get the condition that a filter of X is empty.
; That test has one form alone and another one inside the condition of a filter,
; so that INTERSECTION_SHARE_CONDITIONS took it for a new one, again and again.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= X
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (>= (bag.count t
            (bag.filter
              (lambda ((s (Tuple Int Int)))
                (or (> a 0)
                    (= (as bag.empty (Bag (Tuple Int Int)))
                      (bag.filter
                        (lambda ((x (Tuple Int Int)))
                          (and (= a 0) (> ((_ tuple.select 0) x) ((_ tuple.select 1) s))))
                        X))))
              (bag.inter_min X (bag (tuple 1 1) 1))))
          1))
    Y)))
(check-sat)

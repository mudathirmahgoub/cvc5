; REQUIRES: unrestricted-mode
; "(0 t) is in the product of column 0 of X and Y" becomes a membership in a
; column of a join, and the rules for bag.setof make a semi-join of that join.
; INTERSECTION_SHARE_CONDITIONS did not see that a side cut down by the
; semi-join satisfies the condition, and added it again and again.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int Int Int)))
(assert (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (>= (bag.count (tuple 0 ((_ tuple.select 0) t))
            (table.product
              (bag.map (lambda ((x (Tuple Int Int))) (tuple ((_ tuple.select 0) x))) X)
              Y))
          1))
    (bag.inter_min X
      (bag.setof
        (bag.map
          (lambda ((z (Tuple Int Int Int)))
            (tuple ((_ tuple.select 1) z) ((_ tuple.select 1) z)))
          Z))))))
(check-sat)

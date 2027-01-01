; REQUIRES: unrestricted-mode
; As intersection_share_outer_row, for a count of the intersection: every row of
; the map has 0 in its second column, and (= s.0 t.1), a condition on a row s of
; Y and the row t of Z, became (= t.0 t.1).
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.inter_min X
    (bag.filter
      (lambda ((t (Tuple Int Int)))
        (= 1 (bag.count (tuple 1 0)
          (bag.inter_min
            (bag.filter
              (lambda ((s (Tuple Int Int)))
                (= ((_ tuple.select 0) s) ((_ tuple.select 1) t)))
              Y)
            (bag.map
              (lambda ((u (Tuple Int Int))) (tuple ((_ tuple.select 1) u) 0))
              Z)))))
      Z)))))
(check-sat)

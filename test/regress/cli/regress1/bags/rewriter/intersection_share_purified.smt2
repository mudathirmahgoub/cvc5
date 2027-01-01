; REQUIRES: unrestricted-mode
; The map makes the row (tuple 1 1), so the filter by Z2 is ground on that side
; and preprocessing puts a skolem in its place. INTERSECTION_SHARE_CONDITIONS
; did not see that the skolem is the other side's condition and added it again,
; and the preprocessor crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Z1 (Bag (Tuple Int)))
(declare-const Z2 (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)) Z2) 1))
    (bag.inter_min
      (table.product
        (bag.filter (lambda ((x (Tuple Int))) (= ((_ tuple.select 0) x) 1)) X)
        Z1)
      (bag.map
        (lambda ((x (Tuple Int)))
          (tuple ((_ tuple.select 0) x) ((_ tuple.select 0) x)))
        X))))))
(check-sat)

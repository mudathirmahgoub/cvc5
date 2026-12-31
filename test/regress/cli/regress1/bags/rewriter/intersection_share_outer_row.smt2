; REQUIRES: unrestricted-mode
; A filter of Y inside the condition of the filter of Z, on both rows. The rules
; called the row of Y by the name of the row of Z, (> s.0 t.1) became
; (> t.0 t.1) when INTERSECTION_SHARE_CONDITIONS gave it to the bag of one row,
; and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.inter_min X
    (bag.filter
      (lambda ((t (Tuple Int Int)))
        (not (= (as bag.empty (Bag (Tuple Int Int)))
          (bag.inter_min (bag (tuple 0 0) 1)
            (bag.filter
              (lambda ((s (Tuple Int Int)))
                (> ((_ tuple.select 0) s) ((_ tuple.select 1) t)))
              Y)))))
      Z)))))
(check-sat)

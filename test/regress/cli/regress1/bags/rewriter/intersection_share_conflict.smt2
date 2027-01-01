; REQUIRES: unrestricted-mode
; No row has both 1 and 2 in column 1. INTERSECTION_SHARE_CONDITIONS gives each
; filter the condition of the other, which makes both the empty bag.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (not (=
  (bag.map
    (lambda ((t (Tuple Int Int)))
      (tuple (bag.card (bag.inter_min
        (bag.filter
          (lambda ((x (Tuple Int Int)))
            (and (= ((_ tuple.select 0) x) ((_ tuple.select 0) t))
                 (= ((_ tuple.select 1) x) 1)))
          X)
        (bag.filter
          (lambda ((x (Tuple Int Int)))
            (and (= ((_ tuple.select 0) x) ((_ tuple.select 0) t))
                 (= ((_ tuple.select 1) x) 2)))
          Y)))))
    Y)
  (bag.map (lambda ((t (Tuple Int Int))) (tuple 0)) Y))))
(check-sat)

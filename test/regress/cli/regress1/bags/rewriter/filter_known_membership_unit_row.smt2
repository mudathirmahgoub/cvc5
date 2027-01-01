; REQUIRES: unrestricted-mode
; X has no columns, so the row of X in a row of its product with Y is
; tuple.unit. FILTER_KNOWN_MEMBERSHIP built that row from its last column,
; column -1, and crashed.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag UnitTuple))
(declare-const Y (Bag (Tuple Int)))
(assert (not (=
  (bag.filter
    (lambda ((t (Tuple Int)))
      (and (> ((_ tuple.select 0) t) 0) (>= (bag.count tuple.unit X) 1)))
    (table.product X Y))
  (bag.filter
    (lambda ((t (Tuple Int))) (> ((_ tuple.select 0) t) 0))
    (table.product X Y)))))
(check-sat)

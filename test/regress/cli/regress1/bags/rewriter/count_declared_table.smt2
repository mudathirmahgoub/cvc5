; REQUIRES: unrestricted-mode
; The solver learns (bag.count (tuple 0 1) Y) = 2 from the first case of Y, so
; the rewriter must keep that count over Y. COUNT_MAP_CONST_PROBE used to turn
; it into a count over a projection of a filter of Y, and the answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const Y (Bag (Tuple Int Int)))
(assert (or (= Y (bag (tuple 0 1) 2)) (= Y (bag (tuple 5 1) 3))))
(assert (not (= (bag (tuple 1) 1)
                (bag.setof (bag.map (lambda ((t (Tuple Int Int)))
                                      (tuple ((_ tuple.select 1) t)))
                                    Y)))))
(check-sat)

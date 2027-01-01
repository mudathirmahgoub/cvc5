; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; As filter_map_outer_row, for MAP_MAP: the inner map of the one row of Y gives
; {(1, s.1)}, which is {s} for every row s of M. MAP_MAP read s.1 in the row of
; Y, and the answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const Y (Bag (Tuple Int Int)))
(declare-const A (Bag (Tuple Int Int)))
(define-fun M () (Bag (Tuple Int Int))
  (bag.map (lambda ((x (Tuple Int Int))) (tuple 1 ((_ tuple.select 0) x))) A))
(assert (= Y (bag (tuple 0 0) 1)))
(assert (not (= M
  (bag.filter
    (lambda ((s (Tuple Int Int)))
      (= (bag s 1)
        (bag.map
          (lambda ((u (Tuple Int Int)))
            (tuple ((_ tuple.select 0) u) ((_ tuple.select 1) s)))
          (bag.difference_subtract
            (bag.map
              (lambda ((q (Tuple Int Int)))
                (tuple ((_ tuple.select 0) s) ((_ tuple.select 0) q)))
              Y)
            (ite (= ((_ tuple.select 0) s) 1)
              (as bag.empty (Bag (Tuple Int Int)))
              Y)))))
    M))))
(check-sat)

; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; As empty_intersection_outer_row, with the assertion that some row is kept: the
; answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const U (Bag (Tuple Int)))
(declare-const V (Bag (Tuple Int)))
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (= U V (bag (tuple 1) 1)))
(assert (= A B (bag (tuple 0 2) 1)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (table.product
    (bag.filter
      (lambda ((u (Tuple Int)))
        (= (as bag.empty (Bag (Tuple Int Int)))
          (bag.inter_min
            (bag.filter
              (lambda ((s (Tuple Int Int)))
                (and (= ((_ tuple.select 1) s) 2)
                  (= ((_ tuple.select 0) u) 1)))
              A)
            B)))
      U)
    V))))
(check-sat)

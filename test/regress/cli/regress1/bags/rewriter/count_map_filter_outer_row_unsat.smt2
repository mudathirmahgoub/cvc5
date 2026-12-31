; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; As count_map_filter_outer_row, with the assertion that some row of Z is kept:
; the condition was true, and the answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (= Y (bag (tuple 5 0) 1)))
(assert (= A B (bag (tuple 3 0) 1)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.filter
    (lambda ((z (Tuple Int Int)))
      (not (= (as bag.empty (Bag (Tuple Int Int Int)))
        (bag.filter
          (lambda ((s (Tuple Int Int Int)))
            (bag.member (tuple ((_ tuple.select 2) s))
              (bag.difference_subtract
                (bag.map
                  (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t)))
                  (bag.filter
                    (lambda ((t (Tuple Int Int)))
                      (= (bag (tuple 0 5 5) 1)
                        (bag.map
                          (lambda ((q (Tuple Int Int)))
                            (tuple ((_ tuple.select 0) s)
                              ((_ tuple.select 0) t)
                              ((_ tuple.select 0) q)))
                          Y)))
                    B))
                (ite (= ((_ tuple.select 0) s) 0)
                  (as bag.empty (Bag (Tuple Int)))
                  X))))
          (bag.map
            (lambda ((x (Tuple Int Int)))
              (tuple 0 ((_ tuple.select 0) z) ((_ tuple.select 0) x)))
            A)))))
    Z))))
(check-sat)

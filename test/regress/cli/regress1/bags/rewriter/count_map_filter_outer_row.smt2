; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; COUNT_MAP_FILTER_KEYS reads the condition on a row t of B for the row of A that
; is looked up, 3, and (0 t.0 q.0), for the row q of Y, becomes (0 3 5). The
; lambda over q had the variable of the lambda over the rows of A, so this
; became (0 5 5): the condition was true, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (= Y (bag (tuple 5 0) 1)))
(assert (bag.member (tuple 1 1) Z))
(assert (= A B (bag (tuple 3 0) 1)))
(assert (= (as bag.empty (Bag (Tuple Int Int)))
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
    Z)))
(check-sat)

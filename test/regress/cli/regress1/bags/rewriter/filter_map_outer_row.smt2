; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; FILTER_MAP puts the condition on a row s of the map of A under the lambda of
; that map. There s.0 is 1, so the map of Y is the same map, with the same
; variable. FILTER_MAP then moved (> u.1 s.1), on a row of Y and a row of A,
; under the map of Y, where it compared the row of Y with itself. No row of A
; was dropped, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Y (Bag (Tuple Int Int)))
(declare-const A (Bag (Tuple Int Int)))
(define-fun M () (Bag (Tuple Int Int))
  (bag.map (lambda ((x (Tuple Int Int))) (tuple 1 ((_ tuple.select 0) x))) A))
(assert (not (= M
  (bag.filter
    (lambda ((s (Tuple Int Int)))
      (= (as bag.empty (Bag (Tuple Int Int)))
        (bag.filter
          (lambda ((u (Tuple Int Int)))
            (> ((_ tuple.select 1) u) ((_ tuple.select 1) s)))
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

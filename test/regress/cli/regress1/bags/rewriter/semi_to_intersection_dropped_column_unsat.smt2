; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; As semi_to_intersection_dropped_column, with the assertion that the result is not
; (7) once: the answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (= X (bag.union_disjoint (bag (tuple 7 1) 1) (bag (tuple 7 2) 1))))
(assert (= Z X))
(assert (not (= (bag (tuple 7) 1)
  (bag.setof
    (bag.map (lambda ((x (Tuple Int Int))) (tuple ((_ tuple.select 0) x)))
      (bag.filter
        (lambda ((x (Tuple Int Int)))
          (bag.member (tuple ((_ tuple.select 0) x) ((_ tuple.select 1) x)) Z))
        X))))))
(check-sat)

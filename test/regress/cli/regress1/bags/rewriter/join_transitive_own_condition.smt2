; REQUIRES: unrestricted-mode
; FILTER_JOIN_TRANSITIVE carries a condition across a join, but not one that the
; component it lands on has already: FILTER_INTO_SETOF would move it into that
; component, FILTER_FILTER would merge it with the same condition there, and the
; two rules would undo each other forever. Here both sides of the join on
; column 0 already keep only the values that occur in Z.
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int)))
(define-fun J ((x (Bag (Tuple Int))) (y (Bag (Tuple Int Int)))) (Bag (Tuple Int Int Int))
  (bag.filter (lambda ((t (Tuple Int Int Int))) (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
    (table.product
      (bag.setof (bag.filter (lambda ((a (Tuple Int))) (not (= (as bag.empty (Bag (Tuple Int))) (bag.filter (lambda ((z (Tuple Int))) (= ((_ tuple.select 0) z) ((_ tuple.select 0) a))) Z)))) x))
      (bag.setof (bag.filter (lambda ((b (Tuple Int Int))) (not (= (as bag.empty (Bag (Tuple Int))) (bag.filter (lambda ((z (Tuple Int))) (= ((_ tuple.select 0) z) ((_ tuple.select 0) b))) Z)))) y)))))
(assert (not (= (J X Y) (J X (bag.setof Y)))))
(check-sat)

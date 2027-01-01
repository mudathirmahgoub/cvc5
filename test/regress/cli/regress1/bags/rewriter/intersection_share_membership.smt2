; REQUIRES: unrestricted-mode
; INTERSECTION_SHARE_CONDITIONS gave the condition "is a row of Y1" to a side
; that is part of Y1 already, SEMI_TO_INTERSECTION made it an intersection with
; Y1 again, and the rewriter went round.
; COMMAND-LINE: --simplification=none
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Y1 (Bag (Tuple Int)))
(declare-const Y2 (Bag (Tuple Int Int)))
(declare-const Z1 (Bag (Tuple Int)))
(declare-const Z2 (Bag (Tuple Int Int)))
(declare-const R (Bag (Tuple Int Int)))
(assert (= R (bag.setof (bag.map (lambda ((t (Tuple Int Int Int Int Int))) (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t))) (bag.filter (lambda ((t (Tuple Int Int Int Int Int))) (and (= ((_ tuple.select 2) t) ((_ tuple.select 0) t)) (= ((_ tuple.select 1) t) 0) (= ((_ tuple.select 0) t) ((_ tuple.select 3) t)))) (table.product (bag.map (lambda ((u (Tuple Int))) (tuple ((_ tuple.select 0) u) (+ 1 ((_ tuple.select 0) u)))) (bag.setof Y1)) (table.product (bag.difference_remove (bag.setof Y1) Z1) (bag.difference_remove (bag.map (lambda ((u (Tuple Int))) (tuple ((_ tuple.select 0) u) (+ 1 ((_ tuple.select 0) u)))) (bag.setof Y1)) Z2))))))))
(check-sat)

; REQUIRES: unrestricted-mode
; As join_transitive_implied_constant, with (>= (* a a) 1) implied by (>= a 1).
(set-logic HO_ALL)
(set-info :status sat)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= X (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 0) t)))
 (bag.filter (lambda ((t (Tuple Int Int Int)))
  (and (>= (* ((_ tuple.select 1) t) ((_ tuple.select 1) t)) 1) (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)) (>= ((_ tuple.select 0) t) 1)))
  (table.product X Y)))))
(check-sat)

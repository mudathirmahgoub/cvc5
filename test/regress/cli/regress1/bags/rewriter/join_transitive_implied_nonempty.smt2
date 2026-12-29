; REQUIRES: unrestricted-mode
; DISABLE-TESTER: model
; As join_transitive_implied_constant, with a bag that is not empty by a
; membership in it, which FILTER_KNOWN_NONEMPTY drops.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-fun g (Int) (Bag (Tuple Int)))
(assert (= X (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 0) t)))
 (bag.filter (lambda ((t (Tuple Int Int Int)))
  (and (not (= (as bag.empty (Bag (Tuple Int))) (g ((_ tuple.select 1) t)))) (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)) (>= (bag.count (tuple 7) (g ((_ tuple.select 0) t))) 1)))
  (table.product X Y)))))
(check-sat)

; REQUIRES: unrestricted-mode
; DISABLE-TESTER: model
; FILTER_JOIN_TRANSITIVE does not carry a condition to a component whose own
; conditions imply it: FILTER_INTO_SETOF would move it there, and
; FILTER_CONFLICTING_CONSTANTS would drop it.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const X (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Y (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Z (Bag (Tuple (Nullable Int))))
(declare-fun g ((Nullable Int)) (Bag (Tuple (Nullable Int))))
(assert (= ((_ table.project 0) X) ((_ table.project 1) (bag.filter (lambda ((t (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int)))) (and (= ((_ tuple.select 0) t) ((_ tuple.select 3) t)) (nullable.is_some ((_ tuple.select 3) t)))) (table.product (bag.setof (bag.filter (lambda ((r (Tuple (Nullable Int) (Nullable Int)))) (>= (bag.count (tuple ((_ tuple.select 0) r)) (bag.filter (lambda ((z (Tuple (Nullable Int)))) (nullable.is_some ((_ tuple.select 0) z))) Z)) 1)) X)) (bag.setof (bag.filter (lambda ((r (Tuple (Nullable Int) (Nullable Int)))) (>= (bag.count (tuple (nullable.some 7)) (g ((_ tuple.select 0) r))) 1)) Y)))))))
(check-sat)

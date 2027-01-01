; REQUIRES: unrestricted-mode
; DISABLE-TESTER: model
; As join_transitive_implied_constant, with (nullable.is_some a) implied by a
; membership of a in a column that is never null.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const X (Bag (Tuple (Nullable Int))))
(declare-const Y (Bag (Tuple (Nullable Int) Int)))
(declare-const Z (Bag (Tuple (Nullable Int))))
(assert (= X (bag.map (lambda ((t (Tuple (Nullable Int) (Nullable Int) Int))) (tuple ((_ tuple.select 0) t)))
 (bag.filter (lambda ((t (Tuple (Nullable Int) (Nullable Int) Int)))
  (and (nullable.is_some ((_ tuple.select 1) t)) (= ((_ tuple.select 0) t) ((_ tuple.select 1) t))
   (>= (bag.count (tuple ((_ tuple.select 0) t)) (bag.filter (lambda ((z (Tuple (Nullable Int)))) (nullable.is_some ((_ tuple.select 0) z))) Z)) 1)))
  (table.product X Y)))))
(check-sat)

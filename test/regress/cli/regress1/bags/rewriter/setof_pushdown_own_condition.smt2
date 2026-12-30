; REQUIRES: unrestricted-mode
; SETOF_PUSHDOWN keeps a component C that is a set of one column, also when
; only a condition of its own reads that column: (bag.filter p C) projected
; onto its one column is itself, a set, and PRODUCT_FILTER_LEFT lifts p back
; above the product, so replacing C would be undone and the rewriter would go
; round.
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int)))
(assert (not (=
  (bag.setof (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 1) t)))
    (bag.filter (lambda ((t (Tuple Int Int Int))) (> ((_ tuple.select 0) t) 5))
      (table.product (bag.difference_remove (bag.setof Y) Z) A))))
  (bag.setof (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 1) t)))
    (bag.filter (lambda ((t (Tuple Int Int Int))) (> ((_ tuple.select 0) t) 5))
      (table.product (bag.difference_remove (bag.setof (bag.setof Y)) Z) A)))))))
(check-sat)

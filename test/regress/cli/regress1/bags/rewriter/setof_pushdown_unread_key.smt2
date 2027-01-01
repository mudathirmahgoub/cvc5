; REQUIRES: unrestricted-mode
; SETOF_PUSHDOWN keeps a component C that is a set, that nothing above the
; product reads and whose column 0 is a key: C projected onto column 0 is a
; set, so its bag.setof would go away again (SETOF_OF_SET) and the rewriter
; would go round. Here C has the rows (y, y + 1).
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (not (=
  (bag.setof (bag.map (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 2) t)))
    (table.product
      (bag.difference_remove
        (bag.map (lambda ((y (Tuple Int))) (tuple ((_ tuple.select 0) y) (+ 1 ((_ tuple.select 0) y)))) (bag.setof Y))
        Z)
      A)))
  (bag.setof (bag.map (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 2) t)))
    (table.product
      (bag.difference_remove
        (bag.map (lambda ((y (Tuple Int))) (tuple ((_ tuple.select 0) y) (+ 1 ((_ tuple.select 0) y)))) (bag.setof (bag.setof Y)))
        Z)
      A))))))
(check-sat)

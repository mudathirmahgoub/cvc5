; REQUIRES: unrestricted-mode
; SETOF_PUSHDOWN keeps a component that is a set and whose columns are all
; kept: (bag.setof (bag.setof B)) projected onto its one column is
; (bag.setof B) again (MAP_IDENTITY, SETOF_SETOF), so replacing it would be
; undone and the rewriter would go round. Here nothing reads B's column.
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int)))
(assert (not (= (bag.setof (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t)))
                                     (table.product (bag.setof A) (bag.setof B))))
                (bag.setof (bag.map (lambda ((t (Tuple Int Int Int))) (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t)))
                                     (table.product A B))))))
(check-sat)

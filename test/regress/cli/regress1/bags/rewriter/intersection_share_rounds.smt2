; REQUIRES: unrestricted-mode
; SELECT DISTINCT a, b FROM x WHERE a = 2
; INTERSECT
; SELECT a, count(*) FROM y GROUP BY a
; with and without "a = 2" on the groups. INTERSECTION_SHARE_CONDITIONS adds it
; to the groups in three rounds. The first turns them into the bag of one row.
; The second adds a test of that row, (= (ite (>= ..) 2 0) 2). The third changes
; nothing.
; CPC printing fails on a table.aggr without group columns.
; EXPECT: unsat
; DISABLE-TESTER: cpc
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(define-fun is2 ((t (Tuple Int Int))) Bool (= ((_ tuple.select 0) t) 2))
(define-fun groups () (Bag (Tuple Int Int))
  ((_ table.aggr 0)
    (lambda ((y (Tuple Int)) (acc (Tuple Int Int)))
      (tuple ((_ tuple.select 0) y) (+ ((_ tuple.select 1) acc) 1)))
    (tuple 0 0)
    (bag.map (lambda ((y (Tuple Int Int))) (tuple ((_ tuple.select 0) y))) Y)))
(assert (not (=
  (bag.inter_min (bag.setof (bag.filter is2 X)) groups)
  (bag.inter_min (bag.setof (bag.filter is2 X)) (bag.filter is2 groups)))))
(check-sat)

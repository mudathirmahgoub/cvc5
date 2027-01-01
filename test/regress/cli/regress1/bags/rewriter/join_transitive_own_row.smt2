; REQUIRES: unrestricted-mode
; DISTINCT over a join of Y with the rows (b, b) of X,
;   SELECT DISTINCT y.a, y.b FROM Y y JOIN X x ON y.a = x.a
;   WHERE x.a = x.b AND (y.a, y.a) IN (SELECT a, b FROM X)
; FILTER_JOIN_TRANSITIVE gave x the condition on y, (x.a, x.a) is in X. Every row
; of X with a = b satisfies it, so it went away again, and so on without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.setof
    (bag.map
      (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int Int Int)))
          (and (= ((_ tuple.select 0) t) ((_ tuple.select 2) t)) (= ((_ tuple.select 2) t) ((_ tuple.select 3) t))
               (bag.member (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t)) X)))
        (table.product Y X)))))))
(check-sat)

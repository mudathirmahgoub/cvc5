; REQUIRES: unrestricted-mode
; A join with a table of one row or none, and each group's largest a,
;   SELECT z.a, MAX(z.a) FROM (SELECT DISTINCT 1 AS n FROM X) o
;   JOIN (SELECT DISTINCT a, b FROM Z) z ON o.n = z.b GROUP BY z.a
; There is nothing to group before this join. AGGREGATE_OVER_JOIN grouped the one
; row, the rules for (bag e 1) undid it, and so on without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int (Nullable Int))))
(assert (not (= (as bag.empty (Bag (Tuple Int (Nullable Int))))
  ((_ table.aggr 1)
    (lambda ((t (Tuple (Nullable Int) Int (Nullable Int))) (s (Tuple Int (Nullable Int))))
      (tuple ((_ tuple.select 1) t)
             (ite (nullable.is_null ((_ tuple.select 1) s))
                  (nullable.some ((_ tuple.select 1) t))
                  (ite (>= ((_ tuple.select 1) t) (nullable.val ((_ tuple.select 1) s)))
                       (nullable.some ((_ tuple.select 1) t))
                       ((_ tuple.select 1) s)))))
    (tuple 0 (as nullable.null (Nullable Int)))
    (bag.filter
      (lambda ((t (Tuple (Nullable Int) Int (Nullable Int))))
        (= ((_ tuple.select 0) t) ((_ tuple.select 2) t)))
      (table.product
        (ite (= X (as bag.empty (Bag (Tuple Int))))
             (as bag.empty (Bag (Tuple (Nullable Int))))
             (bag (tuple (nullable.some 1)) 1))
        (bag.setof Z)))))))
(check-sat)

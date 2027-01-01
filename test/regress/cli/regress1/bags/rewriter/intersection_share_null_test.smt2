; REQUIRES: unrestricted-mode
; COMMAND-LINE: --preprocess-only
; The values b of X that are in Y, and that a join of Y and Z gives,
;   SELECT DISTINCT x.b FROM X x
;   WHERE EXISTS (SELECT 1 FROM Y y, X u WHERE y.b = x.b AND y.b IS NOT NULL)
;     AND x.b IN (SELECT y.b FROM Y y JOIN Z z ON y.b = z.b AND y.a = z.b
;                 WHERE y.a IS NOT NULL)
; INTERSECTION_SHARE_CONDITIONS shared the condition
;   (>= (ite (nullable.is_some b) (bag.count (tuple b b) Y) 0) 1)
; as if it was no membership. Next to (nullable.is_some b) it is one, which
; SEMI_TO_INTERSECTION makes a new intersection of, and so on without end.
; EXPECT: unknown
(set-logic HO_ALL)
(declare-const X (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Y (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Z (Bag (Tuple Int (Nullable Int))))
(assert (not (= (as bag.empty (Bag (Tuple (Nullable Int))))
  (bag.setof
    (bag.filter
      (lambda ((r (Tuple (Nullable Int))))
        (bag.member r
          (bag.setof
            (bag.map
              (lambda ((s (Tuple (Nullable Int) (Nullable Int) Int (Nullable Int)))) (tuple ((_ tuple.select 1) s)))
              (bag.filter
                (lambda ((s (Tuple (Nullable Int) (Nullable Int) Int (Nullable Int))))
                  (and (nullable.is_some ((_ tuple.select 0) s))
                       (= ((_ tuple.select 1) s) ((_ tuple.select 3) s))
                       (= ((_ tuple.select 0) s) ((_ tuple.select 3) s))))
                (table.product Y Z))))))
      (bag.map
        (lambda ((x (Tuple (Nullable Int) (Nullable Int)))) (tuple ((_ tuple.select 1) x)))
        (bag.filter
          (lambda ((x (Tuple (Nullable Int) (Nullable Int))))
            (not (= (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int))))
              (bag.filter
                (lambda ((s (Tuple (Nullable Int) (Nullable Int) (Nullable Int) (Nullable Int))))
                  (and (nullable.is_some ((_ tuple.select 1) s))
                       (= ((_ tuple.select 1) x) ((_ tuple.select 1) s))))
                (table.product Y X)))))
          X)))))))
(check-sat)

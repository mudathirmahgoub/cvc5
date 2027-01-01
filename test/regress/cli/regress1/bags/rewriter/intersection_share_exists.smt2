; REQUIRES: unrestricted-mode
; The values b of X that a join of X and Z gives,
;   SELECT DISTINCT x.b FROM X x WHERE EXISTS
;     (SELECT 1 FROM X y JOIN Z z ON y.a = z.a AND y.b = z.a
;      WHERE y.a IS NOT NULL AND (y.b IS NOT NULL OR z.a IS NULL) AND y.b = x.b)
; INTERSECTION_SHARE_CONDITIONS shared the test that the rows y are not none. Next
; to the condition that x.b is not null it is the membership of (x.b, x.b) in X,
; which SEMI_TO_INTERSECTION makes a new intersection of, and so on without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Z (Bag (Tuple (Nullable Int) Int)))
(assert (not (= (as bag.empty (Bag (Tuple (Nullable Int))))
  (bag.setof
    (bag.map
      (lambda ((x (Tuple (Nullable Int) (Nullable Int)))) (tuple ((_ tuple.select 1) x)))
      (bag.filter
        (lambda ((x (Tuple (Nullable Int) (Nullable Int))))
          (not (= (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable Int) Int)))
            (bag.filter
              (lambda ((s (Tuple (Nullable Int) (Nullable Int) (Nullable Int) Int)))
                (and (nullable.is_some ((_ tuple.select 0) s))
                     (or (nullable.is_some ((_ tuple.select 1) s)) (nullable.is_null ((_ tuple.select 2) s)))
                     (= ((_ tuple.select 0) s) ((_ tuple.select 2) s))
                     (= ((_ tuple.select 1) s) ((_ tuple.select 2) s))
                     (= ((_ tuple.select 1) x) ((_ tuple.select 1) s))))
              (table.product X Z)))))
        X))))))
(check-sat)

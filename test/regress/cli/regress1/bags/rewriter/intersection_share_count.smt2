; REQUIRES: unrestricted-mode
; The rows of X whose column b is both in Y and the number of rows of Z,
;   SELECT * FROM X x WHERE x.b IS NOT NULL AND x.b IN
;     (SELECT b FROM Y WHERE b IS NOT NULL INTERSECT SELECT COUNT(*) FROM Z)
; INTERSECTION_SHARE_CONDITIONS gave the row of COUNT(*) the condition that it is
; not null. A COUNT(*) never is, so the filter of X dropped the condition
; (NOT_NULL_COLUMNS), and so on without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Y (Bag (Tuple (Nullable Int) (Nullable Int))))
(declare-const Z (Bag (Tuple Int)))
(assert (not (= (as bag.empty (Bag (Tuple (Nullable Int) (Nullable Int))))
  (bag.filter
    (lambda ((x (Tuple (Nullable Int) (Nullable Int))))
      (not (= (as bag.empty (Bag (Tuple (Nullable Int))))
        (bag.inter_min
          (bag.setof
            (bag.map (lambda ((y (Tuple (Nullable Int) (Nullable Int)))) (tuple ((_ tuple.select 1) y)))
              (bag.filter
                (lambda ((y (Tuple (Nullable Int) (Nullable Int))))
                  (and (nullable.is_some ((_ tuple.select 1) y))
                       (= ((_ tuple.select 1) x) ((_ tuple.select 1) y))))
                Y)))
          (bag.filter
            (lambda ((z (Tuple (Nullable Int)))) (= ((_ tuple.select 1) x) ((_ tuple.select 0) z)))
            (bag (tuple (bag.fold
              (lambda ((z (Tuple Int)) (s (Nullable Int)))
                (nullable.some (+ (nullable.val s) 1)))
              (nullable.some 0)
              Z)) 1))))))
    (bag.filter
      (lambda ((x (Tuple (Nullable Int) (Nullable Int)))) (nullable.is_some ((_ tuple.select 1) x)))
      X)))))
(check-sat)

; REQUIRES: unrestricted-mode
; The rows of X, unless a join of Y and Z gives the row (q, 5),
;   SELECT * FROM X WHERE NOT EXISTS
;     (SELECT q, 5 FROM X INTERSECT SELECT z.b, z.a FROM Y y JOIN Z z ON y.a = z.a)
; INTERSECTION_SHARE_CONDITIONS gave the one row (q, 5) the conditions of the join.
; They went into its count, where the next round did not see them, and so on
; without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const q (Nullable Int))
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int (Nullable Int))))
(assert (not (= (as bag.empty (Bag (Tuple Int)))
  (bag.filter
    (lambda ((x (Tuple Int)))
      (= (as bag.empty (Bag (Tuple (Nullable Int) Int)))
         (bag.inter_min
           (bag.setof (bag.map (lambda ((u (Tuple Int))) (tuple q 5)) X))
           (bag.setof
             (bag.map
               (lambda ((t (Tuple Int Int Int (Nullable Int))))
                 (tuple ((_ tuple.select 3) t) ((_ tuple.select 2) t)))
               (bag.filter
                 (lambda ((t (Tuple Int Int Int (Nullable Int))))
                   (= ((_ tuple.select 0) t) ((_ tuple.select 2) t)))
                 (table.product Y Z)))))))
    X))))
(check-sat)

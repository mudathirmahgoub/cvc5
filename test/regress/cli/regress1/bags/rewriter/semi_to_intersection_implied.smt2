; REQUIRES: unrestricted-mode
; SQL's SELECT DISTINCT x.a FROM x JOIN y ON x.a = y.a WHERE y.a IN (SELECT a
; FROM z). SEMI_TO_INTERSECTION took "x.a is in Z" out of the filter of the join,
; and FILTER_JOIN_TRANSITIVE put it back, as x.a = y.a and y.a is in Z.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int)))
  (bag.setof
    (bag.map (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int)))
          (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
        (table.product X
          (bag.filter
            (lambda ((y (Tuple Int)))
              (>= (bag.count (tuple ((_ tuple.select 0) y)) Z) 1))
            Y))))))))
(check-sat)

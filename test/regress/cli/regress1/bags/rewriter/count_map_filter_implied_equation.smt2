; REQUIRES: unrestricted-mode
; COUNT_MAP_FILTER_CORRELATED took (= a t.0) out of the filter of the join, whose
; rows have 1 in column 0 by the filter of X, and FILTER_JOIN_TRANSITIVE put it
; back.
; EXPECT: sat
; DISABLE-TESTER: model
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int Int)))
      (and (= ((_ tuple.select 0) t) ((_ tuple.select 2) t))
           (= ((_ tuple.select 0) t) a)))
    (table.product
      (bag.setof (bag.filter (lambda ((x (Tuple Int Int))) (= ((_ tuple.select 0) x) 1)) X))
      Y)))))
(check-sat)

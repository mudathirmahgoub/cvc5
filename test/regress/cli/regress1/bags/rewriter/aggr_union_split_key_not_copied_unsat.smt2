; REQUIRES: unrestricted-mode
; As aggr_union_split_key_not_copied, with the assertion that there are not two
; rows: the answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(assert (= A (bag.union_disjoint (bag (tuple 1) 1) (bag (tuple 2) 1))))
(assert (not (= (bag (tuple (nullable.some 2)) 2)
  ((_ table.aggr 0)
    (lambda ((t (Tuple Int)) (s (Tuple (Nullable Int))))
      (tuple (nullable.some (+ (nullable.val ((_ tuple.select 0) s)) 1))))
    (tuple (nullable.some 0))
    (bag.union_disjoint A A)))))
(check-sat)

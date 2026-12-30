; REQUIRES: unrestricted-mode
; A lemma that the bags solver sends while it goes over the classes of bags can
; add a term that merges two of them, which failed an assertion.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Y2 (Bag (Tuple Int Int)))
(declare-const Z2 (Bag (Tuple Int Int)))
(assert (or (= Y2 (bag (tuple 0 1) 1)) (= Y2 (bag.union_disjoint (bag (tuple 1 0) 1) (bag (tuple 0 1) 1)))))
(assert (not (= (bag.setof (bag.map (lambda ((t (Tuple Int Int Int Int Int Int))) (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t))) (bag.filter (lambda ((t (Tuple Int Int Int Int Int Int))) (= ((_ tuple.select 3) t) ((_ tuple.select 4) t))) (table.product (bag.difference_remove (bag.setof Y2) Z2) (table.product Y2 Z2))))) (bag (tuple 0 1) 1))))
(check-sat)

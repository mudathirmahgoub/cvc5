; REQUIRES: unrestricted-mode
; The rows of one side are a map of an intersection with Z, so their column 0 is
; in Z. INTERSECTION_SHARE_CONDITIONS gave that side "column 0 is in Z" again and
; again.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int)))
  (bag.filter
    (lambda ((t (Tuple Int))) (>= (bag.count (tuple ((_ tuple.select 0) t)) Z) 1))
    (bag.setof
      (bag.filter
        (lambda ((t (Tuple Int)))
          (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t)) X) 1))
        (bag.map (lambda ((t (Tuple Int Int))) (tuple ((_ tuple.select 0) t))) X)))))))
(check-sat)

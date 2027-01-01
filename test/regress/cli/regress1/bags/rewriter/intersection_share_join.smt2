; REQUIRES: unrestricted-mode
; A condition moves from one side of an INTERSECT to the other, for a join j:
;   SELECT * FROM j WHERE (b, a) IN (SELECT * FROM w) INTERSECT SELECT * FROM y
;   SELECT * FROM j INTERSECT SELECT * FROM y WHERE (b, a) IN (SELECT * FROM w)
; INTERSECTION_SHARE_CONDITIONS gives it to the side that lacks it. It did so
; again and again, and the preprocessor never ended.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(declare-const W (Bag (Tuple Int Int)))
(define-fun J () (Bag (Tuple Int Int))
  (bag.map
    (lambda ((t (Tuple Int Int Int Int)))
      (tuple ((_ tuple.select 0) t) ((_ tuple.select 3) t)))
    (bag.filter
      (lambda ((t (Tuple Int Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product X Z))))
(define-fun inW ((t (Tuple Int Int))) Bool
  (>= (bag.count (tuple ((_ tuple.select 1) t) ((_ tuple.select 0) t)) W) 1))
(assert (not (=
  (bag.inter_min (bag.setof (bag.filter inW J)) (bag.setof Y))
  (bag.inter_min (bag.setof J) (bag.setof (bag.filter inW Y))))))
(check-sat)

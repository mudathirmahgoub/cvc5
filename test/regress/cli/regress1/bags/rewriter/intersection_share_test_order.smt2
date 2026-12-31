; REQUIRES: unrestricted-mode
; The bag of one row, filtered by p and q, is
;   (bag (tuple a a) (ite (and p q) 2 0)).
; The rewriter renames the variables of the lambdas around it, which can put q
; before p. INTERSECTION_SHARE_CONDITIONS then added (and q p) as a new test,
; again and again.
; EXPECT: sat
; DISABLE-TESTER: model
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (= X
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (= Y
        (bag.filter
          (lambda ((s (Tuple Int Int)))
            (= X
              (bag.filter
                (lambda ((x (Tuple Int Int)))
                  (and (= ((_ tuple.select 0) x) ((_ tuple.select 0) s))
                       (= ((_ tuple.select 0) x) ((_ tuple.select 0) t))))
                (bag.inter_min Y (bag (tuple a a) 2)))))
          X)))
    X)))
(check-sat)

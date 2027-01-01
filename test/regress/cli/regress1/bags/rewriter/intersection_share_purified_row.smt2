; REQUIRES: unrestricted-mode
; INTERSECTION_SHARE_CONDITIONS turns the bag of one row into
; (bag (tuple a a) (ite (> a 5) 2 0)), and preprocessing puts a skolem in place
; of the ite. The rule then added (> a 5) again, for a new skolem each time.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const a Int)
(declare-const R (Bag (Tuple Int Int)))
(assert (= R
  (bag.inter_min
    (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 0) t) 5)) X)
    (bag (tuple a a) 2))))
(assert (not (= R (as bag.empty (Bag (Tuple Int Int))))))
(assert (<= a 5))
(check-sat)

; REQUIRES: unrestricted-mode
; As aggr_join_count_if_constant, with the assertion that the count is not 0: the
; answer was sat.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const p Bool)
(declare-const x (Bag (Tuple Int Int)))
(declare-const y (Bag (Tuple Int)))
(define-fun f ((t (Tuple Int Int Int)) (s (Tuple Int (Nullable Int)))) (Tuple Int (Nullable Int))
  (let ((c ((_ tuple.select 1) s)))
    (tuple ((_ tuple.select 0) t)
      (ite p (nullable.some (+ (nullable.val c) 1)) c))))
(assert (not p))
(assert (= x (bag (tuple 1 5) 1)))
(assert (= y (bag (tuple 5) 1)))
(assert (not (= (bag (tuple 1 (nullable.some 0)) 1)
  ((_ table.aggr 0) f (tuple 0 (nullable.some 0))
    (bag.filter
      (lambda ((t (Tuple Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product x y))))))
(check-sat)

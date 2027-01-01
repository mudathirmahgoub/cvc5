; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; AGGREGATE_OVER_JOIN over a count that stops at 1: its condition reads the count
; itself, so it is not the count of the rows where the condition holds. It was
; taken for one, which gave 2, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const x (Bag (Tuple Int Int)))
(declare-const y (Bag (Tuple Int)))
(define-fun f ((t (Tuple Int Int Int)) (s (Tuple Int (Nullable Int)))) (Tuple Int (Nullable Int))
  (let ((c ((_ tuple.select 1) s)))
    (tuple ((_ tuple.select 0) t)
      (ite (or (= ((_ tuple.select 1) t) 0) (= c (nullable.some 1)))
        c
        (nullable.some (+ (nullable.val c) 1))))))
(assert (= x (bag (tuple 1 5) 1)))
(assert (= y (bag (tuple 5) 2)))
(assert (= (bag (tuple 1 (nullable.some 1)) 1)
  ((_ table.aggr 0) f (tuple 0 (nullable.some 0))
    (bag.filter
      (lambda ((t (Tuple Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product x y)))))
(check-sat)

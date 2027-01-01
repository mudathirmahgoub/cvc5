; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; AGGREGATE_OVER_JOIN over a count whose condition reads no column, as with a
; parameter p of the query,
;   SELECT x.k, COUNT(CASE WHEN p THEN 1 END) FROM x JOIN y ON x.a = y.a
;   GROUP BY x.k
; The condition was dropped and every row counted: the count 0 was not found, and
; the answer was unsat.
; EXPECT: sat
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
(assert (= (bag (tuple 1 (nullable.some 0)) 1)
  ((_ table.aggr 0) f (tuple 0 (nullable.some 0))
    (bag.filter
      (lambda ((t (Tuple Int Int Int)))
        (= ((_ tuple.select 1) t) ((_ tuple.select 2) t)))
      (table.product x y)))))
(check-sat)

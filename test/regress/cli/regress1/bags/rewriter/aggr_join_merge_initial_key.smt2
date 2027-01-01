; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; AGGREGATE_JOIN_MERGE of two aggregates of X by the same key. The step of the
; second skips the first row of a group, where its accumulator still has the
; initial key 7. With the initial key 0 of the first it would skip none.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(assert (= X (bag (tuple 1) 2)))
(assert (= (bag (tuple 1 1 1) 1)
  (bag.filter
    (lambda ((r (Tuple Int Int Int)))
      (= ((_ tuple.select 0) r) ((_ tuple.select 1) r)))
    (table.product
      ((_ table.aggr 0)
        (lambda ((t (Tuple Int)) (s (Tuple Int))) (tuple ((_ tuple.select 0) t)))
        (tuple 0) X)
      ((_ table.aggr 0)
        (lambda ((t (Tuple Int)) (s (Tuple Int Int)))
          (tuple ((_ tuple.select 0) t)
            (ite (= ((_ tuple.select 0) s) 7)
              ((_ tuple.select 1) s)
              (+ ((_ tuple.select 1) s) 1))))
        (tuple 7 0) X)))))
(check-sat)

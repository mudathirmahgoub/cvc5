; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; As aggr_union_split_key_not_copied, with three parts, the second with nulls only:
;   SELECT SUM(b) FROM (SELECT a, a AS b FROM A UNION ALL SELECT a, NULL FROM A
;   UNION ALL SELECT a, a FROM A) GROUP BY a
; The aggregate of that part had no column at all, and cvc5 crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const A (Bag (Tuple Int)))
(declare-const V (Bag (Tuple (Nullable Int))))
(assert (= A (bag (tuple 1) 1)))
(assert (= (bag (tuple (nullable.some 2)) 1)
  ((_ table.aggr 0)
    (lambda ((t (Tuple Int (Nullable Int))) (s (Tuple (Nullable Int))))
      (let ((v ((_ tuple.select 1) t)) (c ((_ tuple.select 0) s)))
        (tuple (ite (nullable.is_null v) c
          (ite (nullable.is_null c) v
            (nullable.some (+ (nullable.val v) (nullable.val c))))))))
    (tuple (as nullable.null (Nullable Int)))
    (bag.union_disjoint
      (bag.map (lambda ((t (Tuple Int))) (tuple ((_ tuple.select 0) t) (nullable.some ((_ tuple.select 0) t)))) A)
      (bag.union_disjoint
        (bag.map (lambda ((t (Tuple Int))) (tuple ((_ tuple.select 0) t) (as nullable.null (Nullable Int)))) A)
        (bag.map (lambda ((t (Tuple Int))) (tuple ((_ tuple.select 0) t) (nullable.some ((_ tuple.select 0) t)))) A))))))
(check-sat)

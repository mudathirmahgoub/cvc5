; REQUIRES: unrestricted-mode
; Both sides keep the rows (k v) of X for which v is the sum of the values that Y
; has for k. FILTER_AGGREGATE moved (= g.0 t.0), a condition on a group g and the
; enclosing row t, into the aggregate, so that the filter could not become a
; membership any more, and there was no answer.
; EXPECT: unsat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(define-fun sums () (Bag (Tuple Int Int))
  ((_ table.aggr 0)
    (lambda ((y (Tuple Int Int)) (acc (Tuple Int Int)))
      (tuple ((_ tuple.select 0) y)
             (+ ((_ tuple.select 1) acc) ((_ tuple.select 1) y))))
    (tuple 0 0) Y))
(assert (not (=
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (not (= (as bag.empty (Bag (Tuple Int Int)))
              (bag.filter
                (lambda ((g (Tuple Int Int)))
                  (and (= ((_ tuple.select 0) g) ((_ tuple.select 0) t))
                       (= ((_ tuple.select 1) g) ((_ tuple.select 1) t))))
                sums))))
    X)
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t)) sums) 1))
    X))))
(check-sat)

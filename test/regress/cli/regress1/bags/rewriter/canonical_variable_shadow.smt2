; REQUIRES: unrestricted-mode
; The solver substitutes a term that contains the filter over Y2 into a lambda
; with the same canonical variable. The lambda rewriter renamed the inner
; variable and the bags rewriter renamed it back, forever.
; COMMAND-LINE: --simplification=none
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Y2 (Bag (Tuple Int Int)))
(declare-const R (Bag (Tuple Int Int)))
(assert (= R
  (bag.setof
    (bag.map
      (lambda ((t (Tuple Int Int Int Int)))
        (tuple ((_ tuple.select 1) t) ((_ tuple.select 1) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int Int Int)))
          (and (> ((_ tuple.select 2) t) 0)
               (= ((_ tuple.select 0) t) 1)
               (= ((_ tuple.select 3) t) ((_ tuple.select 0) t))))
        (table.product
          ((_ table.aggr 0)
            (lambda ((u (Tuple Int Int)) (a (Tuple Int Int)))
              (tuple ((_ tuple.select 0) u) (+ 1 ((_ tuple.select 1) a))))
            (tuple 0 0) Y2)
          (bag.setof Y2)))))))
(check-sat)

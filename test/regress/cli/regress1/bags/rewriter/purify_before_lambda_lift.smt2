; REQUIRES: unrestricted-mode
; The bags solver purifies a part of the group before lambda lifting registers a
; definition for the same skolem, which failed an assertion in SkolemDefManager.
; COMMAND-LINE: --simplification=none
; EXPECT: sat
(set-logic HO_ALL)
(declare-const Y2 (Bag (Tuple Int Int)))
(declare-const Z2 (Bag (Tuple Int Int)))
(declare-const R (Bag (Tuple Int)))
(assert (= R
  (bag.setof
    (bag.map
      (lambda ((t (Tuple Int Int Int Int Int Int))) (tuple ((_ tuple.select 4) t)))
      (bag.filter
        (lambda ((t (Tuple Int Int Int Int Int Int)))
          (and (not (= ((_ tuple.select 0) t) 1))
               (not (= ((_ tuple.select 5) t) 0))
               (= ((_ tuple.select 5) t) ((_ tuple.select 0) t))))
        (table.product
          (bag.setof Y2)
          (table.product
            (bag.difference_remove (bag.setof Y2) Z2)
            ((_ table.aggr 0)
              (lambda ((u (Tuple Int Int)) (a (Tuple Int Int)))
                (tuple ((_ tuple.select 0) u) (+ 1 ((_ tuple.select 1) a))))
              (tuple 0 0) Y2))))))))
(check-sat)

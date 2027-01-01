; REQUIRES: unrestricted-mode
; The rows t of Y for which X without t, counted per key, is X.
; A lemma that the bags solver sends while it goes over the classes of bags can
; add a table.group term to a class that comes later, which crashed. Here the
; solver reads the condition for v and for (0, 0), and with v = (0, 0) the two
; table.group terms are congruent.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const v (Tuple Int Int))
(assert (bag.member v
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (= X
        ((_ table.aggr 0)
          (lambda ((x (Tuple Int Int)) (acc (Tuple Int Int)))
            (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) acc) 1)))
          (tuple 0 0)
          (bag.difference_subtract X (bag t 1)))))
    Y)))
(check-sat)

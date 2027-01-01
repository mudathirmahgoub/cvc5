; REQUIRES: unrestricted-mode
; FILTER_JOIN_TRANSITIVE gives the join the condition on x. Preprocessing puts a
; skolem in place of the count in R there, and not in the filter of X. The rule
; did not see that the join has the condition and added it again, and the
; preprocessor crashed.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const a Int)
(declare-const b Int)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int)))
(declare-const P (Bag (Tuple Int Int)))
(declare-const R (Bag (Tuple Int Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int)))
      (= ((_ tuple.select 0) t) ((_ tuple.select 1) t)))
    (table.product
      Y
      (bag.setof
        (bag.filter
          (lambda ((x (Tuple Int)))
            (and (or (>= (bag.count (tuple ((_ tuple.select 0) x) ((_ tuple.select 0) x)) P) 1)
                     (>= (bag.count (tuple b 0 0) R) 1))
                 (> a 3)))
          X)))))))
(check-sat)

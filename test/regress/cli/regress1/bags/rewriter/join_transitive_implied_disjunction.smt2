; REQUIRES: unrestricted-mode
; DISABLE-TESTER: model
; FILTER_JOIN_TRANSITIVE gave the join the condition of Y on its column 1, that
; it is greater than 5 or that a is greater than 3. FILTER_INTO_SETOF moved it
; to the rows of X, which are all greater than 5, so it went again, and the
; rewriter went round.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const a Int)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int Int)))
      (= ((_ tuple.select 0) t) ((_ tuple.select 2) t)))
    (table.product
      (bag.setof
        (bag.filter (lambda ((x (Tuple Int))) (> ((_ tuple.select 0) x) 5)) X))
      (bag.setof
        (bag.filter
          (lambda ((y (Tuple Int Int)))
            (and (> ((_ tuple.select 0) y) 0)
                 (or (> ((_ tuple.select 1) y) 5) (> a 3))))
          Y)))))))
(check-sat)

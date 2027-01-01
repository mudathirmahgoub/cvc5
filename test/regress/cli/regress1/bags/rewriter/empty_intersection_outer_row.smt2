; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; PRODUCT_FILTER_LEFT turns the filter of U into a filter of the join, over a
; new row variable. The rule for the emptiness of an intersection took the same
; variable for a row of the intersection, so it read (= u.0 1), on a row of U,
; as fixing column 0 of that row to 1. It then looked for (1, 2) in A and B,
; which is not there, kept the row of U, and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const U (Bag (Tuple Int)))
(declare-const V (Bag (Tuple Int)))
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (= U V (bag (tuple 1) 1)))
(assert (= A B (bag (tuple 0 2) 1)))
(assert (= (as bag.empty (Bag (Tuple Int Int)))
  (table.product
    (bag.filter
      (lambda ((u (Tuple Int)))
        (= (as bag.empty (Bag (Tuple Int Int)))
          (bag.inter_min
            (bag.filter
              (lambda ((s (Tuple Int Int)))
                (and (= ((_ tuple.select 1) s) 2)
                  (= ((_ tuple.select 0) u) 1)))
              A)
            B)))
      U)
    V)))
(check-sat)

; REQUIRES: unrestricted-mode
; COMMAND-LINE:
; COMMAND-LINE: --simplification=none
; SEMI_TO_INTERSECTION where the output leaves out a column of the membership,
;   SELECT DISTINCT a FROM X WHERE (a, b) IN (SELECT a, b FROM Z)
; It gave the column a of X INTERSECT Z without the DISTINCT: (7) twice, for (7, 1)
; and (7, 2), and the answer was unsat.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(assert (= X (bag.union_disjoint (bag (tuple 7 1) 1) (bag (tuple 7 2) 1))))
(assert (= Z X))
(assert (= (bag (tuple 7) 1)
  (bag.setof
    (bag.map (lambda ((x (Tuple Int Int))) (tuple ((_ tuple.select 0) x)))
      (bag.filter
        (lambda ((x (Tuple Int Int)))
          (bag.member (tuple ((_ tuple.select 0) x) ((_ tuple.select 1) x)) Z))
        X)))))
(check-sat)

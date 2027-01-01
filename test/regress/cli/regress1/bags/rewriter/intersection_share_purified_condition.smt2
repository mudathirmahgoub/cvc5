; REQUIRES: unrestricted-mode
; SELECT a FROM y INTERSECT
; SELECT a FROM x WHERE a IN (SELECT count(*) FROM v)
; Preprocessing puts a skolem in place of the bag of the count in the condition.
; INTERSECTION_SHARE_CONDITIONS has to take the condition in its original form:
; the skolem looks like a table that the first side does not read, and that side
; would get the condition again and again.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const V (Bag (Tuple Int Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int)))
  (bag.inter_min
    (bag.setof
      (bag.map (lambda ((y (Tuple Int Int))) (tuple ((_ tuple.select 0) y))) Y))
    (bag.setof
      (bag.filter
        (lambda ((x (Tuple Int)))
          (>= (bag.count (tuple ((_ tuple.select 0) x)) (bag (tuple (bag.card V)) 1))
              1))
        X))))))
(check-sat)

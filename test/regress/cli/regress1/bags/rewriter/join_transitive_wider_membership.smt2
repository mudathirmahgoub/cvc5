; REQUIRES: unrestricted-mode
; A join with a set, and two memberships in columns of W,
;   SELECT * FROM X x JOIN (SELECT DISTINCT a, b FROM Z WHERE a IN (SELECT a FROM W))
;   z ON x.a = z.a WHERE (x.a, x.b) IN (SELECT a, b FROM W)
; FILTER_JOIN_TRANSITIVE gave x.a the condition on z.a, x.a IN (SELECT a FROM W).
; (x.a, x.b) IN (SELECT a, b FROM W) says it already, so FILTER_KNOWN_MEMBERSHIP
; dropped it, and so on without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Z (Bag (Tuple Int Int)))
(declare-const W (Bag (Tuple Int Int Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int Int Int Int)))
  (bag.filter
    (lambda ((t (Tuple Int Int Int Int)))
      (and (= ((_ tuple.select 0) t) ((_ tuple.select 2) t))
           (>= (bag.count (tuple ((_ tuple.select 0) t) ((_ tuple.select 1) t))
                   (bag.map (lambda ((w (Tuple Int Int Int))) (tuple ((_ tuple.select 0) w) ((_ tuple.select 1) w))) W)) 1)))
    (table.product X
      (bag.setof
        (bag.filter
          (lambda ((z (Tuple Int Int)))
            (>= (bag.count (tuple ((_ tuple.select 0) z))
                   (bag.map (lambda ((w (Tuple Int Int Int))) (tuple ((_ tuple.select 0) w))) W)) 1))
          Z)))))))
(check-sat)

; REQUIRES: unrestricted-mode
; The rows z of Z without a pair of Y and X that a subquery on z gives,
;   SELECT * FROM Z z WHERE NOT EXISTS
;     (SELECT DISTINCT y.b FROM Y y, X x WHERE (y.a, y.a, x.b) IN
;        (SELECT y.a, y.b, y.a FROM W w, Y y WHERE z.a <> w.a))
; PRODUCT_SWAP orders the factors of a product by node id. The factor that reads z
; gets another id when z is renamed, and the name of z depends on the order of
; the factors, so they were swapped and z was renamed without end.
; EXPECT: sat
(set-logic HO_ALL)
(declare-const X (Bag (Tuple Int Int)))
(declare-const Y (Bag (Tuple Int Int)))
(declare-const W (Bag (Tuple Int)))
(declare-const Z (Bag (Tuple Int)))
(assert (not (= (as bag.empty (Bag (Tuple Int)))
  (bag.filter
    (lambda ((z (Tuple Int)))
      (= (as bag.empty (Bag (Tuple Int)))
         (bag.setof
           (bag.map
             (lambda ((t (Tuple Int Int Int Int))) (tuple ((_ tuple.select 1) t)))
             (bag.filter
               (lambda ((t (Tuple Int Int Int Int)))
                 (bag.member (tuple ((_ tuple.select 0) t) ((_ tuple.select 0) t) ((_ tuple.select 3) t))
                   (bag.map
                     (lambda ((s (Tuple Int Int Int)))
                       (tuple ((_ tuple.select 1) s) ((_ tuple.select 2) s) ((_ tuple.select 1) s)))
                     (bag.filter
                       (lambda ((s (Tuple Int Int Int)))
                         (not (= ((_ tuple.select 0) z) ((_ tuple.select 0) s))))
                       (table.product W Y)))))
               (table.product Y X))))))
    Z))))
(check-sat)

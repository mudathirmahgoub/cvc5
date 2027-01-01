; REQUIRES: unrestricted-mode
; FILTER_JOIN_TRANSITIVE does not carry (nullable.is_some a) to a column that
; another conjunct fixes to (nullable.some 1): FILTER_CONFLICTING_CONSTANTS would
; drop it as implied, and the two rules would undo each other forever.
(set-logic HO_ALL)
(set-info :status sat)
(declare-const staff (Bag (Tuple (Nullable Int) (Nullable Int) (Nullable String))))
(declare-const team (Bag (Tuple (Nullable Int) (Nullable String))))
(assert (= ((_ table.project 2) staff) ((_ table.project 1) (bag.filter (lambda ((t (Tuple (Nullable Int) (Nullable String) (Nullable Int) (Nullable Int) (Nullable String)))) (= ((_ tuple.select 0) t) (nullable.some 1))) (bag.filter (lambda ((t (Tuple (Nullable Int) (Nullable String) (Nullable Int) (Nullable Int) (Nullable String)))) (and (nullable.is_some ((_ tuple.select 0) t)) (= ((_ tuple.select 0) t) ((_ tuple.select 3) t)))) (table.product team staff))))))
(check-sat)

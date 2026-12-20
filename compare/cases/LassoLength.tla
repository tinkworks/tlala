---- MODULE LassoLength ----
\* A liveness violation reachable by a path of length 1 or 2; TLC's choice of lasso depends on its
\* random fingerprint, so the length of the counterexample is not comparable.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x' = 1 \/ x' = 2 \/ (x \in {1, 2} /\ x' = x)
Spec == Init /\ [][Next]_x
Never == <>(x = 3)
====

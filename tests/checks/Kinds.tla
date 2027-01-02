---- MODULE Kinds ----
\* Steps that the fairness compares with a number: one gives `x` another number, and another a string, which can't be
\* compared with one.
EXTENDS Naturals
CONSTANT With
VARIABLES n, x
Init == n = 0 /\ x = 0
Next == n = 0 /\ n' = 1 /\ (x' = 2 \/ (With /\ x' = "a"))
One == n = 0 /\ n' = 1 /\ x' = 1
Spec == Init /\ [][Next]_<<n, x>> /\ WF_<<n, x>>(One)
Moves == <>(n = 1)
====

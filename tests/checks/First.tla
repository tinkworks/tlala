---- MODULE First ----
\* A standard module's name that another module has first.
EXTENDS FirstNat, Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Ranged == x \in Nat
====

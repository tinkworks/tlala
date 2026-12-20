---- MODULE TrueConjunct ----
\* A conjunct that is TRUE in the temporal formula, as when a fairness term is taken out of a spec.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ TRUE
====

---- MODULE Pending ----
EXTENDS Naturals
\* An `ENABLED` in a step reads its own next values, not what the step around it has changed so far.
VARIABLES f, y
Init == f = [i \in 1..2 |-> 0] /\ y = TRUE
Next == /\ f[1] = 0
        /\ f' = [f EXCEPT ![1] = 1]
        /\ y' = ENABLED (f' = [f EXCEPT ![2] = 1] /\ f'[1] = 0)
Inv == y
Off == y = (f[1] = 0)
====

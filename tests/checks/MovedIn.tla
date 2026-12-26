---- MODULE MovedIn ----
EXTENDS Naturals
VARIABLE v
Up == ENABLED (v' = 2 /\ v # v')
Same == ENABLED (UNCHANGED v /\ v' < 3)
Twice == ENABLED (v' \in {v, v + 1} /\ v' = v + 1)
====

---- MODULE NoDeadlockFlag ----
\* A spec that ends in a state with no successor. TLC reports a deadlock unless run with -deadlock
\* (waaagh and simee do) or the cfg says CHECK_DEADLOCK FALSE.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
====

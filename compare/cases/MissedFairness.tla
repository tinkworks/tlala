---- MODULE MissedFairness ----
\* Without a fairness term the behavior may stay at x = 0 for ever, so <>(x = 1) fails.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x = 0 /\ x' = 1
Next == Step \/ (x = 1 /\ x' = 1)
Spec == Init /\ [][Next]_x
Live == Init /\ [][Next]_x /\ WF_x(Step)
Reaches == <>(x = 1)
====

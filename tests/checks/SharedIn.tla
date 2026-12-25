---- MODULE SharedIn ----
EXTENDS Naturals
VARIABLES a, b
Diff == a' = 1 /\ b' = 2
Never == ~ENABLED Diff
Twice == ~ENABLED (a' = 1 /\ a' = 2)
Kept == ~ENABLED (a' = 1 /\ UNCHANGED b)
Step == a' = 1 /\ b' = 1
Init == a = 0 /\ b = 0
====

---- MODULE Able ----
\* A set that reads a variable only to compare a step's value with it: `Can` is `{x}`.
EXTENDS Integers
VARIABLES x, y
Init == x = 1 /\ y = {}
Add == y = {} /\ y' = {1} /\ UNCHANGED x
Move == y = {1} /\ x = 1 /\ x' = 2 /\ UNCHANGED y
Next == Add \/ Move
Can == {n \in 1..2 : ENABLED (x' = n /\ UNCHANGED x)}
Part == y \subseteq Can
All == \A n \in Can : n = 1
Pick == \E n \in Can : y' = {n} /\ x' = 3 - n
====

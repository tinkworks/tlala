---- MODULE Still ----
\* A step that changes nothing is held to the action constraints too: an error in one stops the check.
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
Stay == UNCHANGED <<x, y>>
Next == Stay \/ (x' = 1 - x /\ UNCHANGED y)
Fault == <<>>[1] = 0
Part == IF x' = x THEN <<>>[1] = 0 ELSE TRUE
Moves == x' # x
====

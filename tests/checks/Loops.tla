---- MODULE Loops ----
\* A loop that breaks `Ends` at every `x` below `Top`: the counterexample is the one nearest the start.
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Top == 6
Init == x = 0 /\ y = 0
Up == x < Top /\ x' = x + 1 /\ y' = y
Flip == y' = 1 - y /\ x' = x
Next == Up \/ Flip
Spec == Init /\ [][Next]_vars /\ WF_vars(Flip)
Ends == <>(x = Top)
====

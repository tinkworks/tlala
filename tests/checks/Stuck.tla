---- MODULE Stuck ----
EXTENDS Naturals
\* A SPECIFICATION that says nothing about a step.
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init
Fair == Init /\ WF_x(Next)
Inv == x = 0
====

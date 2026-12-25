---- MODULE Primed ----
EXTENDS Naturals
\* A parameter that is primed, of operators too large to copy.
VARIABLE x
Same(v) == v' = v /\ v+v+v+v+v+v+v+v+v+v+v+v >= 0
Through(v) == Same(v) /\ v+v+v+v+v+v+v+v+v+v+v+v >= 0
Able(v) == ENABLED (x' = x + 1 /\ v' = v) /\ v+v+v+v+v+v+v+v+v+v+v+v >= 0
Init == x = 0
Next == x' \in 0..3 /\ ~Same(x)
Deep == x' \in 0..3 /\ ~Through(x)
Can == ~Able(x)
Inv == x < 3
====

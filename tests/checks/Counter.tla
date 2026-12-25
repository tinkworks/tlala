---- MODULE Counter ----
\* What `Refine` refines, with a constant and a variable to give.
EXTENDS Naturals
CONSTANT Max
VARIABLE n
Init == n = 0
Up == n < Max /\ n' = n + 1
Reset == n = Max /\ n' = 0
Spec == Init /\ [][Up \/ Reset]_n /\ WF_n(Up \/ Reset)
Bounded == n <= Max
Grows == n' = n + 1
====

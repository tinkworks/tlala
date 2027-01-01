---- MODULE Grid ----
EXTENDS Naturals
CONSTANT N
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0
Next == \/ a < N /\ a' = a + 1 /\ UNCHANGED <<b, c, d, e>>
        \/ b < N /\ b' = b + 1 /\ UNCHANGED <<a, c, d, e>>
        \/ c < N /\ c' = c + 1 /\ UNCHANGED <<a, b, d, e>>
        \/ d < N /\ d' = d + 1 /\ UNCHANGED <<a, b, c, e>>
        \/ e < N /\ e' = e + 1 /\ UNCHANGED <<a, b, c, d>>
Spec == Init /\ [][Next]_vars
Small == a + b + c + d + e <= 5 * N
====

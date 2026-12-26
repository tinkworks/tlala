---- MODULE Moved ----
\* An `ENABLED` in a module whose variable stands for an expression: in there it has a next value of its own.
EXTENDS Naturals
VARIABLES a, b
M == INSTANCE MovedIn WITH v <- a + 1
Init == a = 0 /\ b = 0
Next == a' = 1 - a /\ b' = (b + 1) % 5
Can == M!Up \/ a = 1
Few == M!Up \/ b < 3
Step == [][M!Up \/ b < 3]_b
Only == M!Up /\ Next
Always == M!Same /\ M!Twice
====

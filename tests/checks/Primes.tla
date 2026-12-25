---- MODULE Primes ----
EXTENDS Naturals
\* A recursive operator that primes only variables may be given what reads them.
VARIABLES x, y
vars == <<x, y>>
RECURSIVE R(_)
R(n) == IF n = 0 THEN x' = x + 1 /\ UNCHANGED y ELSE R(n - 1)
Keep(n) == n = 0 /\ UNCHANGED vars
RECURSIVE S(_)
S(n) == IF n = 0 THEN Keep(n) ELSE S(n - 1)
F(v) == R(v)
Init == x = 0 /\ y = 0
Next == R(y)
Wrapped == F(y) \/ S(y)
Inv == x < 3
====

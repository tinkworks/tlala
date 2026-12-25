---- MODULE Again ----
\* A constant and a variable declared twice are still one each.
EXTENDS Naturals
CONSTANT N
CONSTANT N
VARIABLE x
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Below == x < 3
====

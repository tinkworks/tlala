---- MODULE Assume ----
EXTENDS Naturals
CONSTANT N
ASSUME N > 0
ASSUME N < 3
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % N
Half == x' = (x + 1) \div x
====

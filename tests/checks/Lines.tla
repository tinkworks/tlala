---- MODULE Lines ----
\* Lines of a config that TLC refuses whether or not the name is used, and one that it doesn't look at.
EXTENDS Naturals
CONSTANT C
VARIABLE x
A == 1
B == 2
Two(n) == n
Changes == x
Holds == TRUE
Init == x = 0
Next == x < 2 /\ x' = x + C
Small == x < 2
THEOREM Fact == TRUE
====

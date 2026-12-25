---- MODULE Given ----
EXTENDS Naturals
\* Several lines of a config for one name.
CONSTANT k
VARIABLE x
Two == 2
Nine == 9
Lim == 5
Init == x = 1
Next == x < 4 /\ x' = x + 1
K == x < k
L == x < Lim
====

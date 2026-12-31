---- MODULE OneOf ----
\* Lines of a config about one definition that several modules see, and lines about what another line puts in place of a
\* name.
EXTENDS OneOfLeft, OneOfRight
CONSTANT K
VARIABLE x
A == 5 - 4
Late == 6 + 1
Moves == x + 8
Init == x = 0
Next == x < 3 /\ x' = x + 1
Low == x < Lim
LowA == x < A
LowSum == x < Sum
LowK == x < K
LowMoves == x < Moves
LowAdd == x < Add(0)
Unused == x < 9
Other(n) == n + 2
I == INSTANCE OneOfLow
LowMember == x < I!Sum
====

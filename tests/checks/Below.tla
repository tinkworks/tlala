---- MODULE Below ----
\* What `Rounds` instances, with a recursive operator of its own.
EXTENDS Naturals
CONSTANT k
VARIABLE x
Under == x < k
RECURSIVE Down(_)
Down(n) == IF n = 0 THEN 0 ELSE 1 + Down(n - 1)
UnderDown == x < Down(k)
====

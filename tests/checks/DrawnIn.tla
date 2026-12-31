---- MODULE DrawnIn ----
\* Actions of an instance that puts something in place of its names: TLC takes nothing apart in it.
EXTENDS Naturals
CONSTANT Top
VARIABLE v
Up(n) == v + n <= Top /\ v' = v + n
Any == Up(1) \/ Up(2) \/ \E n \in 3..4 : Up(n)
====

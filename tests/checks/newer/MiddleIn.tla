---- MODULE MiddleIn ----
EXTENDS Integers
VARIABLES v, w
One == v' = (v + 1) % 5 /\ w' = w
Both == One \cdot (v' = v /\ w' = (w + v) % 3)
To(n) == One \cdot (v' = n % 5 /\ w' = w)
====

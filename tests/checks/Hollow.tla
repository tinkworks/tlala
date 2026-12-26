---- MODULE Hollow ----
\* An empty set is in any other, and yet a set that can't be worked out is an error.
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = {} /\ y = 0
Next == y' = 1 - y /\ UNCHANGED x
Fault == x \subseteq 1..Head(<<>>)
Part == x \in SUBSET (1..Head(<<>>))
Low == x \subseteq 1..2
====

---- MODULE Deeper ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE GivenOwn
Init == x = 1
Next == x < 4 /\ x' = x + 1
JL == I!L
====

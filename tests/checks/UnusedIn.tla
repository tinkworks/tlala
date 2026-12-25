---- MODULE UnusedIn ----
EXTENDS Naturals
VARIABLE v
Double == v + 1
Can == ENABLED (v' = 1 /\ Double' = 2)
====

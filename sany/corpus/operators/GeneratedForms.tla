---- MODULE GeneratedForms ----
EXTENDS Naturals
CONSTANTS a, S, T
X == CASE a -> 1 [] OTHER -> 2
Y == {(1 \in U) : U \in {S, T}}
Z == {1 \in S, 2 \in T}
INSTANCE M WITH a <- +
USE TRUE
INSTANCE M WITH a <- -
----
HIDE TRUE
INSTANCE M WITH a <- ~
THEOREM TRUE
====

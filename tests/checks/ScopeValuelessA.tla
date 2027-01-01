---- MODULE ScopeValuelessA ----
CONSTANT c
R(a) == <<a, c>>
---- MODULE N ----
CONSTANT k
---- MODULE O ----
P == <<c, k>>
Q == P
====
J == INSTANCE O
====
I == INSTANCE N WITH k <- 25
====

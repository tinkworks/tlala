---- MODULE OnwardIn ----
EXTENDS Integers
VARIABLE x
CONSTANT c
RECURSIVE R(_, _), S(_)
R(T(_), n) == IF n = 0 THEN T(0) ELSE R(S, n - 1)
S(a) == IF a = 0 THEN x + c ELSE R(S, a - 1)
RECURSIVE Q(_, _), P(_)
Q(T(_), n) == IF n = 0 THEN T(0) ELSE Q(P, n - 1)
P(a) == IF a = 0 THEN x' = (x + c) % 3 ELSE Q(P, a - 1)
====

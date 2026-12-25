---- MODULE LevelsState ----
EXTENDS Naturals
CONSTANT c, k(_)
VARIABLE v
A == v'
B == v
LOCAL Z == 1
G(p) == p'
H(p) == k(p)
Q == k(v)
R == c'
ASSUME AA == c = 1
THEOREM TT == [][A]_v
J == INSTANCE LevelsBelow WITH n <- v
====

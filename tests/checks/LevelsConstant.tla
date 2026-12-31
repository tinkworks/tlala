---- MODULE LevelsConstant ----
EXTENDS Naturals
CONSTANT c, k(_)
B == c
H(p) == k(p)
W(p) == c = p
THEOREM CT == c = 1
THEOREM CP == ASSUME c = 1 PROVE k(1) = c
====

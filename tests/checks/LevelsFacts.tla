---- MODULE LevelsFacts ----
CONSTANT c
VARIABLE v, w
THEOREM PP == ASSUME c = 1, NEW n, l :: v = n PROVE v = 1
THEOREM VV == v = 1 /\ w = 1
VO == v = 1 /\ w = 1
CC == c = 1
====

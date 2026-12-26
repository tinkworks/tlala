---- MODULE RecursedIn ----
EXTENDS Naturals
CONSTANT c
RECURSIVE Down(_)
Down(n) == IF n = 0 THEN c ELSE Down(n - 1)
f[n \in 0..3] == IF n = 0 THEN c ELSE f[n - 1]
Uses(n) == Down(n)
Usesf(n) == f[n]
====

---- MODULE RecursingIn ----
EXTENDS Naturals
CONSTANT c
f[n \in 0..2] == IF n = 0 THEN c ELSE f[n - 1]
RECURSIVE Down(_)
Down(n) == IF n = 0 THEN c ELSE Down(n - 1)
Both == <<f[2], Down(2)>>
Four == (c + c + c + c) % 5
====

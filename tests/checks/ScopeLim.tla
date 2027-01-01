---- MODULE ScopeLim ----
EXTENDS Naturals
CONSTANT max
Top == max + 1
Within(n) == <<n < Top, Top>>
F[i \in {1}] == Top
LetTop(n) == LET y == Top IN <<n, y>>
====

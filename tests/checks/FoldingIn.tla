---- MODULE FoldingIn ----
EXTENDS Naturals
CONSTANT c
RECURSIVE Keep(_, _)
Keep(op(_, _), n) == IF n = 0 THEN c ELSE Keep(op, n - 1)
RECURSIVE Last(_, _)
Last(T(_), n) == IF n = 0 THEN T(c) ELSE Last(T, n - 1)
Two(a) == a + 2
Plus == Last(Two, 2)
====

---- MODULE SteppingIn ----
EXTENDS Naturals
VARIABLE v
CONSTANT c
RECURSIVE Up(_)
Up(n) == IF n = 0 THEN v' = c ELSE v' = n \/ Up(n - 1)
====

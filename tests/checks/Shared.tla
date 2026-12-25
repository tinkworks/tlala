---- MODULE Shared ----
EXTENDS Naturals
\* Two variables of an instance that stand for one: in an ENABLED of the module they are still two.
VARIABLE y
I == INSTANCE SharedIn WITH a <- y, b <- y
Init == y = 0
Next == UNCHANGED y
Inside == I!Never
Outside == ~ENABLED I!Diff
Twice == I!Twice
Kept == I!Kept
====

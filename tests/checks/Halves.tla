---- MODULE Halves ----
EXTENDS Naturals
VARIABLE y
I == INSTANCE SharedIn WITH a <- y, b <- 0
Init == y = 0
Next == UNCHANGED y
Inv == ~ENABLED (I!Diff)
====

---- MODULE Stepped ----
EXTENDS Naturals
VARIABLE y
I == INSTANCE SharedIn WITH a <- y, b <- y
Init == y = 0
Next == I!Step
Inv == y = 0
====

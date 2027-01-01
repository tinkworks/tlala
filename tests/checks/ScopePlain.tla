---- MODULE ScopePlain ----
\* Of a module that is instanced with a constant, TLC works out nothing before the first state, in modules nested in it neither.
EXTENDS ScopePlainLib
VARIABLE x
Z == INSTANCE ScopePlainLib WITH k <- 5
LetZ == LET L == INSTANCE ScopePlainLib WITH k <- 6 IN <<L!I!P, L!I!Q>>
Init == x = 2
Next == UNCHANGED x
Kept == <<Z!I!P, Z!I!Q, LetZ>> = <<5, 5, <<6, 6>>>>
NotKept == x # 2 \/ ~Kept
====

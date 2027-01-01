---- MODULE ScopeUnread ----
\* A definition around a nested module that it never reads says nothing of it, whatever it reads (#241).
EXTENDS ScopeConsts, Naturals
VARIABLE x
K == c + 1
I == INSTANCE ScopeCountOnly WITH n <- x
D == I!Count
E == I!Count + c
---- MODULE Mid ----
EXTENDS ScopeConsts
Got == K
====
---- MODULE Reads ----
EXTENDS ScopeConsts
Got == <<D, E>>
====
J == INSTANCE Mid WITH c <- 4
R == INSTANCE Reads WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == <<J!Got, R!Got>> = <<2, <<1, 5>>>>
NotKept == x = 0 \/ ~Kept
====

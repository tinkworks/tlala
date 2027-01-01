---- MODULE ScopeDeep ----
\* A definition of a nested module that one nested in it reads has the innermost constant: `Mid` is named by an
\* `INSTANCE`, so TLC doesn't work its definitions out before the first state (#231).
EXTENDS ScopeConsts
VARIABLE x
---- MODULE Mid ----
EXTENDS ScopeConsts
I == INSTANCE ScopeCountOnly WITH n <- c
D == c
E == I!Count
---- MODULE In ----
EXTENDS ScopeConsts
Got == <<D, E>>
====
K == INSTANCE In WITH c <- 9
Got == <<K!Got, D, E>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<<<9, 9>>, 4, 4>>
NotKept == x = 0 \/ ~Kept
====

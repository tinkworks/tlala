---- MODULE ScopeThrough ----
\* What an instance has of a module that the instanced one extends is the instance's own too: it reads what the instance
\* puts for a variable, named or not, from one nested module or from two.
EXTENDS ScopeConsts, Naturals
VARIABLE x
I == INSTANCE ScopeCounting WITH n <- c
INSTANCE ScopeCounting WITH n <- c
D(a) == I!Small
E == Op(0)
---- MODULE Mid ----
EXTENDS ScopeConsts, Naturals
---- MODULE Low ----
EXTENDS ScopeConsts, Naturals
Got == <<I!Small, D(0), Small, E>>
====
L == INSTANCE Low
Got == <<I!Small, D(0), Small, E>>
Lower == L!Got
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == <<J!Got, J!Lower>> = <<<<TRUE, TRUE, TRUE, <<0, TRUE>>>>, <<TRUE, TRUE, TRUE, <<0, TRUE>>>>>>
Small1 == J!Got[1]
NotSmall1 == x # 1 \/ ~J!Got[1]
====

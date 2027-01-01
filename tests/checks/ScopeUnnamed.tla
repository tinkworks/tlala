---- MODULE ScopeUnnamed ----
\* An unnamed instance of a module with an unnamed instance puts its own `WITH` in the other's (#240).
EXTENDS ScopeConsts, Naturals
VARIABLE x
INSTANCE ScopeUnnamedOnce WITH m <- x + c
---- MODULE Mid ----
EXTENDS ScopeConsts
Got == <<Zm, Count>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == <<J!Got, Zm, Count>> = <<<<5, 5>>, 2, 2>>
NotKept == x = 0 \/ ~Kept
====

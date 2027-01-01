---- MODULE ScopeBeside ----
\* What an unnamed instance has of a module that the instanced one extends reads what that instance puts for a
\* variable, also where a named instance beside it has the module that is extended.
EXTENDS ScopeConsts, Naturals
VARIABLE x
K == INSTANCE ScopeCounter WITH n <- x
INSTANCE ScopeCounting WITH n <- c
---- MODULE Mid ----
EXTENDS ScopeConsts
Ok == Small
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == J!Ok
NotKept == x # 1 \/ ~Kept
====

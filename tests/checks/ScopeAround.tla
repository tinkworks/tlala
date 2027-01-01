---- MODULE ScopeAround ----
\* A module that instances one nested in it is not itself instanced: where another extends it, what it and its unnamed
\* instance define have the value of the spec's own constant in the nested module too.
EXTENDS ScopeConsts, Naturals
INSTANCE ScopeCounting WITH n <- c
K == c + 1
---- MODULE Mid ----
EXTENDS ScopeConsts
Got == <<K, Count>>
====
J == INSTANCE Mid WITH c <- 4
====

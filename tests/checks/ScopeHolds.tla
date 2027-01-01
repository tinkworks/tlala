---- MODULE ScopeHolds ----
EXTENDS ScopeConsts
Held == c
N == INSTANCE ScopeBase WITH b <- c
Nested == N!Bv
Of(a) == <<N!Bv, Held, a, c>>
====

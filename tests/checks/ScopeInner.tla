---- MODULE ScopeInner ----
CONSTANT c
Alone == c
With(a) == <<a, c>>
Deeper == INSTANCE ScopeBase WITH b <- c
====

---- MODULE ScopeTwice ----
\* Two instances of one module with another `WITH` each.
A == INSTANCE ScopeBase WITH b <- 5
INSTANCE ScopeBase WITH b <- 6
VARIABLE v
Init == v = <<A!Bv, Bv>>
Next == UNCHANGED v
Kept == v = <<5, 6>>
====

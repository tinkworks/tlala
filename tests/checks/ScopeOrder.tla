---- MODULE ScopeOrder ----
\* TLC goes through the modules that are extended first: a module in between has the nested module worked out before the
\* copy that reads it is.
EXTENDS ScopeOrderAbove
VARIABLE x
Z == INSTANCE ScopePlainLib WITH k <- 5
Init == x = 2
Next == UNCHANGED x
Kept == <<I!P, I!Q, Z!I!P, Z!I!Q>> = <<1, 1, 5, 1>>
NotKept == x # 2 \/ ~Kept
====

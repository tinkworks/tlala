---- MODULE ScopeRenamed ----
\* A constant that the config replaces is nothing else in a nested module that puts nothing in its place.
EXTENDS ScopeRenamedShared
VARIABLE x
INSTANCE ScopeRenamedLib WITH n <- c
CDef == 1
---- MODULE Mid ----
EXTENDS ScopeRenamedShared
Got == Mine
====
J == INSTANCE Mid
Init == x = 2
Next == UNCHANGED x
Kept == J!Got = 1
NotKept == x # 2 \/ ~Kept
====

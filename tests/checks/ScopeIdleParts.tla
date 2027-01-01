---- MODULE ScopeIdleParts ----
CONSTANT k
---- MODULE Inside ----
P == 1
====
I == INSTANCE Inside
D == I!P
Own == k
====

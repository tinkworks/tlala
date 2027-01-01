---- MODULE ScopeIdleTwo ----
EXTENDS ScopeIdleParts
B1 == INSTANCE ScopeIdleTaken WITH u <- Own
G == B1!Seven
====

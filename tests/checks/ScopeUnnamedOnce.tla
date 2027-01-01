---- MODULE ScopeUnnamedOnce ----
VARIABLE m
INSTANCE ScopeCountOnly WITH n <- m
Zm == m
====

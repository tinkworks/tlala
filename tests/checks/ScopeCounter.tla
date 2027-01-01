---- MODULE ScopeCounter ----
EXTENDS Naturals
VARIABLE n
Small == n < 3
Count == n
Op(a) == <<a, Small>>
====

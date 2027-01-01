---- MODULE ScopeValuelessB ----
EXTENDS ScopeValuelessA
CONSTANT k2
D == <<k2, R(4)>>
Listed == <<{k2, c}, D>>
InLet == LET T == INSTANCE ScopeValuelessA IN <<k2, T!R(6)>>
====

---- MODULE BadLetInFunctionDefInLet ----
\* The same for a function defined in a `LET` (#332).
X == LET f[i \in LET S == {1} IN S] == i IN f
====

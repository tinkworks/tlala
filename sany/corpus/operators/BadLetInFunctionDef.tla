---- MODULE BadLetInFunctionDef ----
\* A `LET` in the set that a defined function takes its argument from (#332).
f[i \in LET S == {1, 2} IN S] == i
====

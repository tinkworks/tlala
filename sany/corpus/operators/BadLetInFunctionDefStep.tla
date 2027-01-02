---- MODULE BadLetInFunctionDefStep ----
\* The same for a function defined in a proof step (#332).
THEOREM TRUE
<1> f[i \in LET S == {1} IN S] == i
<1> QED
====

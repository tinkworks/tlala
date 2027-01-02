---- MODULE BadLetInFunctionDefTuple ----
\* A `LET` in a part of the set of a function defined on pairs (#332).
f[<<a, b>> \in (LET S == {1} IN S) \X {2}] == a
====

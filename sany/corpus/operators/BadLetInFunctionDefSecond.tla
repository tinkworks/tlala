---- MODULE BadLetInFunctionDefSecond ----
\* A `LET` in the second set of a defined function (#332).
f[a \in {1}, b \in (LET S == {1} IN S)] == a
====

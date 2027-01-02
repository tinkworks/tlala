---- MODULE LetInSets ----
\* Where `LET` may be in a set, next to a function definition, where it may not (#332).
f == [<<a, b>> \in (LET S == {1} IN S) \X {2} |-> a]
g[i \in {1}] == LET S == {i} IN S
h[i \in LET RECURSIVE A(_) IN {1}] == i
X == {i \in LET S == {1} IN S : TRUE}
Y == \A i \in LET S == {1} IN S : TRUE
THEOREM TRUE
<1> f[1 \in LET S == {1} IN S]
<1> QED
====

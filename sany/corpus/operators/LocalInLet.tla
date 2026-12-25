---- MODULE LocalInLet ----
\* `LOCAL` before a definition in a `LET` or a `DEFINE` step.
X == LET LOCAL Y == 1
         LOCAL F(a) == a
         Z == 2
         LOCAL f[a \in {1}] == a
         LOCAL a ++ b == a
     IN  Y
THEOREM TRUE
<1>1. DEFINE LOCAL Y == 1
             LOCAL Z == 2
<1>2. W == 1 LOCAL V == 2
<1> QED
====

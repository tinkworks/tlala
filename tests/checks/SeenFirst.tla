---- MODULE SeenFirst ----
\* A `VIEW` that hides what matters: which of the states that it takes for one is found first says what is found at all.
EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLES f, s, n
Init == f = [p \in P |-> {}] /\ s \in {{p} : p \in P} /\ n = 0
Give(p) == p \notin s /\ \E q \in s : f' = [f EXCEPT ![q] = f[p]] /\ s' = {} /\ UNCHANGED n
Grow(p) == p \notin s /\ f' = [f EXCEPT ![p] = @ \cup {p}] /\ s' = s \ {p} /\ n' = Cardinality(s)
Join(p) == n < 2 /\ UNCHANGED f /\ s' = s \cup {p} /\ n' = 0
Next == \E p \in P : Give(p) \/ Grow(p) \/ Join(p)
Seen == <<f, s>>
Sizes == <<s, Cardinality(UNION {f[p] : p \in P})>>
NotTwo == n # 2
Fixed == P
====

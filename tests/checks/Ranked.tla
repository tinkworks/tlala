---- MODULE Ranked ----
\* A `VIEW` with a `SYMMETRY`: TLC takes the view of the least of the states that are the same but for the names, by its own order
\* of the variables. Java has one hash for `Aa` and `BB`, so which of them comes first follows from how many names there are.
EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLES Aa, BB, s
Init == Aa \in P /\ BB \in P /\ s = {}
Next == Aa' \in P /\ BB' \in P /\ \E p \in P : s' = s \cup {p}
Perms == Permutations(P)
First == Aa
Second == BB
Both == <<BB, Cardinality(s)>>
Chosen == s
Few == Cardinality(s) < 2
====

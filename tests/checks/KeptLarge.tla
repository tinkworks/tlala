------------------------------ MODULE KeptLarge ------------------------------
\* Filters of more subsets than can be listed, though few or none pass: a value is asked of `SUBSET S` first.
EXTENDS Integers, FiniteSets
CONSTANT m
VARIABLES x, got

Pairs == {E \in SUBSET (1..30) : E \subseteq 1..2 /\ Cardinality(E) = 2}
Nothing == {E \in SUBSET (1..30) : {31} \subseteq E}
\* 2^20 pass, and none is made.
Many == {E \in SUBSET ((1..5) \X (1..5)) : \A e \in E : e[1] # e[2]}
Init == x = {} /\ got = {}
Next == \/ \E i \in 1..3 : i \notin x /\ x' = x \cup {i} /\ got' = got
        \/ \E i, j \in 1..2 : i # j /\ got' = got \cup {<<i, j>>} /\ x' = x

Asked == /\ (x \in Pairs) = (x = {1, 2})
         /\ x \notin Nothing
         /\ got \in Many
         /\ {<<1, 1>>} \notin Many
         /\ got \in {E \in SUBSET ((1..5) \X (1..5)) : got \subseteq E /\ \A e \in E : e[1] # e[2]}
\* `SUBSET (1..30)` can't be asked about these.
Model == m \notin Pairs
Texts == {"a"} \notin Pairs
Number == 5 \notin Nothing
Changing == 5 \notin {E \in SUBSET (1..30) : x \subseteq E /\ E \subseteq x}
=============================================================================

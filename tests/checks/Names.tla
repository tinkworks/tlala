---- MODULE Names ----
\* Model values, symmetry, a view, and sets and functions of them.
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS Names, None
VARIABLES owner, queue, count
vars == <<owner, queue, count>>
Init == owner = None /\ queue = <<>> /\ count = [n \in Names |-> 0]
Ask(n) == n # owner /\ n \notin {queue[i] : i \in DOMAIN queue} /\ queue' = Append(queue, n) /\ UNCHANGED <<owner, count>>
Take == owner = None /\ queue # <<>> /\ owner' = Head(queue) /\ queue' = Tail(queue)
        /\ count' = [count EXCEPT ![Head(queue)] = IF @ = 2 THEN 2 ELSE @ + 1]
Leave == owner # None /\ owner' = None /\ UNCHANGED <<queue, count>>
Next == (\E n \in Names : Ask(n)) \/ Take \/ Leave
Sym == Permutations(Names)
View == <<owner, queue>>
TypeOK == owner \in Names \cup {None} /\ queue \in Seq(Names) /\ count \in [Names -> 0..2]
Few == Cardinality({n \in Names : count[n] > 0}) < 2
====

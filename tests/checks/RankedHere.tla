---- MODULE RankedHere ----
\* Variables from two modules, and values that are more than a name.
EXTENDS Sequences, RankedMore
VARIABLES log, by
HereInit == Init /\ log = <<>> /\ by = [p \in P |-> 0]
Say(p) == Len(log) < 2 /\ log' = Append(log, p) /\ UNCHANGED <<Aa, BB, s, by>>
Mark(p) == by' = [by EXCEPT ![p] = 1 - @] /\ s' = s \cup {p} /\ Aa' = p /\ UNCHANGED <<BB, log>>
HereNext == \E p \in P : Say(p) \/ Mark(p)
Marked == <<{p \in P : by[p] = 1}, BB>>
Last == <<log, Aa>>
Short == Len(log) < 2
====

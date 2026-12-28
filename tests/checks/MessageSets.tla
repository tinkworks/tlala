---- MODULE MessageSets ----
\* A set of messages made of sets that have names of their own, and what is left of it after two filters.
EXTENDS FiniteSets, Integers
CONSTANT Forbidden
VARIABLES last, sent
Msgs == [body : 1..2, type : {"data"}] \cup [body : {3}, type : {"ack"}]
All == Msgs \cup {[body |-> "none", type |-> "end"]}
Open == {m \in All : m.type # "ack"}
Init == last \in All /\ sent = 0
Next == sent < 2 /\ sent' = sent + 1 /\ last' \in {m \in Open : m.type # last.type}
Types == \E m \in All : m.type = last.type
Data == Cardinality({m \in Open : m.type = "data"}) = 2
Allowed == last.type # Forbidden
====

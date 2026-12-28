---- MODULE Messages ----
\* Messages of several types, whose fields can't be compared: no order fits the set of them, and nothing here needs one.
EXTENDS Integers
CONSTANT Forbidden
VARIABLES last, sent
All == [body : 1..2, type : {"data"}] \cup [body : {"none"}, type : {"ack"}] \cup {[body |-> TRUE, type |-> "end"]}
Init == last \in All /\ sent = 0
Next == sent < 2 /\ sent' = sent + 1 /\ last' \in {m \in All : m.type # last.type}
Types == \E m \in All : m.type = last.type
Allowed == last.type # Forbidden
====

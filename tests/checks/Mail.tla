---- MODULE Mail ----
(* Messages of three sorts whose bodies can't be compared. TLC never puts the set of them all in one
   order here, so it goes through it, asks what is in it and takes elements from it. It needs the order for a
   set that a variable has. *)
EXTENDS Naturals, FiniteSets
VARIABLES last, sent, count

Data == [body : 1..2, kind : {"data"}]
Ack == [body : {"none"}, sort : {"ack"}]
Nack == [body : {<<1>>, <<2>>}, kind : {"nack"}]
Message == Data \cup Ack \cup Nack
Start == [body |-> 1, kind |-> "data"]
vars == <<last, sent, count>>

TypeOK == last \in Message /\ sent \in SUBSET Message /\ count \in 0..2
Counted == sent \in SUBSET Message /\ count \in 0..2
Named == \A m \in Message : "body" \in DOMAIN m
Bodies == Cardinality({("kind" \in DOMAIN m) : m \in Message}) = 2
Part == sent \subseteq Message /\ Message \cap sent = sent /\ sent \ Message = {}
Pairs == \A p \in [msg : Message, n : 1..2] : p.n < 3 /\ "body" \in DOMAIN p.msg
Listed == Cardinality(Message) = 5

Init == last = Start /\ sent = {} /\ count = 0
Pick == \E m \in Message : last' = m /\ count' = (count + 1) % 3 /\ UNCHANGED sent
Send == /\ "sort" \notin DOMAIN last
        /\ last.kind = "data"
        /\ sent' = sent \cup {last}
        /\ UNCHANGED <<last, count>>
Any == sent' = sent \cup {last} /\ UNCHANGED <<last, count>>
Next == Pick \/ Send
Mix == Pick \/ Any
Given == last \in Message /\ sent = {} /\ count = 0
Step == last' \in Message /\ UNCHANGED <<sent, count>>
Sent == [][\A m \in Message : DOMAIN m # DOMAIN last' \/ count' < 3]_vars
====

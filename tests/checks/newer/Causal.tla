---- MODULE Causal ----
\* A log of several nodes, put in an order that its vector clocks allow, and a spec that follows it line by line.
EXTENDS Integers, Sequences, FiniteSets, Json, VectorClocks, TLC
VARIABLES sent, got
Log == ndJsonDeserialize("Causal.ndjson")
InOrder(log) == CausalOrder(log, LAMBDA l : l.vc, LAMBDA l : l.node, LAMBDA vc : DOMAIN vc)
Lines == InOrder(Log)
Set(log) == {log[i] : i \in DOMAIN log}

ASSUME ~IsCausalOrder(Log, LAMBDA l : l.vc)
ASSUME IsCausalOrder(Lines, LAMBDA l : l.vc) /\ Set(Lines) = Set(Log) /\ Len(Lines) = Len(Log)
ASSUME InOrder(<<>>) = <<>>
\* These have one order. A clock without a node has 0 for it.
ASSUME LET a == [node |-> "a", vc |-> [a |-> 1]]
           b == [node |-> "b", vc |-> [a |-> 1, b |-> 1]]
           c == [node |-> "a", vc |-> [a |-> 2, b |-> 1]]
       IN  \A p \in Permutations({a, b, c}) : InOrder(<<p[a], p[b], p[c]>>) = <<a, b, c>>

vars == <<sent, got>>
Init == sent = 0 /\ got = 0
Send == sent' = sent + 1 /\ UNCHANGED got
Get == got < sent /\ got' = got + 1 /\ UNCHANGED sent
Idle == UNCHANGED vars
Next == Send \/ Get \/ Idle
View == <<vars, TLCGet("level")>>
Follows == LET i == TLCGet("level") IN
    /\ i <= Len(Lines)
    /\ CASE Lines[i].event = "send" -> Send
         [] Lines[i].event = "get" -> Get
         [] OTHER -> Idle
\* No behavior of the spec has a second `Send` in the place of the first `Get`.
Strays == LET i == TLCGet("level") IN Follows /\ (Lines[i].event = "get" => Lines[i].node = "a")
Accepted == TLCGet("stats").diameter - 1 = Len(Lines)
NoNode == LET a == [node |-> "a", vc |-> [a |-> 1]] IN got < 1 \/ InOrder(<<a, 1>>) = <<a>>
====

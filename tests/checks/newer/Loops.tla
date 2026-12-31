---- MODULE Loops ----
\* `TLCGet` alone in what a property asks of a loop: TLC 1.7.4 takes it for a constant there, and fails.
EXTENDS Naturals, TLC
VARIABLES x, y
Lev == TLCGet("level")
Init == x = 0 /\ y = 0
Next == \/ x < 3 /\ x' = x + 1 /\ y' = 0
        \/ x = 0 /\ x' = 2 /\ y' = 1
        \/ x = 3 /\ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Count == TLCSet(1, TLCGet(1) + 1)
Counted == Init /\ TLCSet(1, 0) /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)

Three == <>[](Lev = 3)
Four == <>[](Lev = 4)
Settles == <>[](TLCGet("stats").distinct = 5 /\ TLCGet("queue") = 0 /\ TLCGet("generated") = 7)
Never == []<>(TLCGet("distinct") = 6)
Again == <>[](TLCGet(1) = 5)

\* The level tells states apart until the last. TLC 1.7.4 has another view of a state when it looks at its steps than when it
\* found it, so no behavior goes on from the initial state, and every property holds.
View == <<x, IF x = 3 THEN 0 ELSE Lev>>
Tired == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Lev < 3 /\ Next)
Ends == <>(x = 3)
====

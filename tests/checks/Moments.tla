---- MODULE Moments ----
\* `TLCGet` in what a property asks of a loop, and in the fairness: it has what it has once the steps of a state are found.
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

\* The last state is three deep, and is the last of five.
Three == <>[](x + Lev = 6)
Four == <>[](x + Lev = 7)
Shallow == <>[][x + Lev < 5]_<<x, y>>
Often == []<><<x + Lev < 5>>_<<x, y>>
Empty == <>[](x + TLCGet("queue") = 3)
Five == <>[](x + TLCGet("distinct") = 8)
Six == <>[](x + TLCGet("distinct") = 9)
Again == <>[](x + TLCGet(1) = 8)
More == <>[](x + TLCGet(1) = 9)
Tired == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Lev < 3 /\ Next)
Full == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(TLCGet("distinct") < 5 /\ Next)
Ends == <>(x = 3)
\* `y` is hidden: of the two states with `x = 2` the one two deep is kept.
View == x
====

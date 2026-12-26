---- MODULE Viewed ----
\* A `VIEW` with temporal properties: a step is judged by the state it leads to, not by the first that has its view.
EXTENDS Naturals
VARIABLES x, t
Vars == <<x, t>>
Init == x = 0 /\ t = 0
Next == x' = (x + 1) % 4 /\ t' = (t + 1) % 3
Stop == x < 3 /\ x' = x + 1 /\ t' \in 0..2
Turn == x' = x /\ t' = 1 - t
OnlyX == x
Nothing == 0
Runs == Init /\ [][Next]_Vars /\ WF_Vars(Next)
Stops == Init /\ [][Stop]_Vars /\ WF_Vars(Stop)
Turns == Init /\ [][Turn]_Vars /\ WF_Vars(Turn)
Again == []<>(x = 0)
Settles == <>[](x = 3)
Steps == []<><<x' = 0>>_x
Hidden == []<>(t = 2)
Leads == (x = 0) ~> (x = 1)
Moves == []<><<t' # t>>_t
MovesNot == <>[][FALSE]_t
====

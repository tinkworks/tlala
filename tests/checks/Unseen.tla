---- MODULE Unseen ----
\* A `VIEW` that hides what a property or the fairness reads. TLC has a step to a state that it hasn't gone on from yet each
\* time that there is one, else only the first, and the state repeated. A loop that stays in one state must be allowed to take the first
\* step to that.
EXTENDS Naturals
VARIABLES x, y, z
Vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z = FALSE
Flip == y' = 1 - y /\ UNCHANGED <<x, z>>
Pick == y' \in 1..2 /\ UNCHANGED <<x, z>>
Turn == x' = (x + 1) % 3 /\ y' \in 0..2 /\ z' \in BOOLEAN
Flips == Init /\ [][Flip]_Vars
Picks == Init /\ [][Pick]_Vars
Turns == Init /\ [][Turn]_Vars /\ SF_z(Turn)
Nothing == 0
Sum == x + y
Moves == []<><<TRUE>>_y
One == <>[][y' = 1]_y
Two == <>[][y' = 2]_y
Zero == []<>(y = 0)
Sees == []<><<y' = 2>>_z
Leaves == <>(y = 1)
====

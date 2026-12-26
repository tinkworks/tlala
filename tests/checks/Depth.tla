---- MODULE Depth ----
\* `TLCGet("level")`: how deep the state is that a step is from, and 0 for an initial state.
EXTENDS Naturals, TLC
VARIABLES x, l
Lev == TLCGet("level")
ASSUME Lev = 0
Init == x \in 0..1 /\ l = Lev
Next == x' \in {x + 1, x + 2} /\ l' = Lev
Bound == Lev < 4
Step == Lev < 4
Deep == x < 6
Kept == l = Lev
Grows == [][l' = Lev /\ l' > l]_l
Few == l < 3
Ends == Lev < 4 /\ Next
Seen == Init /\ [][Ends]_<<x, l>> /\ WF_<<x, l>>(x < 5 /\ x' = x + 1 /\ l' = l + 1)
More == <>(x > 1)
Far == <<x, Lev>>
Near == x
Short == Lev < 5
Loop == x' = (x + 1) % 3 /\ l' = 0
====

---- MODULE Stopped ----
\* `TLCSet("exit", TRUE)`: the steps of the state that is being looked at are the last ones.
EXTENDS Naturals, TLC
CONSTANT AtOnce
VARIABLES x, y
ASSUME AtOnce => TLCSet("exit", TRUE)
Init == x \in 0..1 /\ y = 0
Ends == Init /\ TLCSet("exit", TRUE)
\* This goes on for ever.
Next == (x' = x + 1 /\ y' = 0) \/ (x' = x + 2 /\ y' = 1)
Quits == Next /\ (x = 3 => TLCSet("exit", TRUE))
Quit == x = 4 => TLCSet("exit", TRUE)
Enough == TLCGet("distinct") > 6 => TLCSet("exit", TRUE)
Small == x < 3
\* Anything but TRUE does nothing.
Short == x < 6 /\ Next
Nothing == TLCSet("exit", FALSE) /\ TLCSet("exit", 3) /\ TLCSet("pause", FALSE) /\ TLCSet("pause", "a")
\* No behavior stays in a state whose steps weren't looked at.
Fair == Init /\ [][Short]_<<x, y>> /\ WF_<<x, y>>(x < 3 /\ Short)
Far == <>(x > 5)
Settles == <>[](x > 5)
Early == x = 2 => TLCSet("exit", TRUE)
====

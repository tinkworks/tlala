---- MODULE Progress ----
\* How much of the check is done, as `TLCGet` says it each time that something is worked out.
EXTENDS Naturals, Sequences, TLC
VARIABLES x, y
\* What TLC says with one worker, from the assumption on: distinct states, those in the queue, the diameter and the level.
Said == <<
    <<"assume", 0, 0, 1, 0>>, <<"init", 0, 0, 1, 0>>, <<"con", 0, 0, 1, 0>>, <<"inv", 1, 1, 1, 0>>, <<"init", 1, 1, 1, 0>>,
    <<"con", 1, 1, 1, 0>>, <<"inv", 2, 2, 1, 0>>, <<"next", 2, 1, 1, 1>>, <<"con", 2, 1, 1, 1>>, <<"acon", 2, 1, 1, 1>>,
    <<"step", 2, 1, 1, 1>>, <<"con", 2, 1, 1, 1>>, <<"acon", 2, 1, 1, 1>>, <<"inv", 3, 1, 2, 1>>, <<"step", 3, 1, 2, 1>>,
    <<"next", 3, 1, 2, 1>>, <<"con", 3, 1, 2, 1>>, <<"acon", 3, 1, 2, 1>>, <<"inv", 4, 1, 2, 1>>, <<"step", 4, 1, 2, 1>>,
    <<"con", 4, 2, 2, 1>>, <<"acon", 4, 2, 2, 1>>, <<"inv", 5, 2, 2, 1>>, <<"step", 5, 2, 2, 1>>, <<"next", 5, 2, 2, 2>>,
    <<"con", 5, 2, 2, 2>>, <<"acon", 5, 2, 2, 2>>, <<"inv", 6, 2, 3, 2>>, <<"step", 6, 2, 3, 2>>, <<"con", 6, 3, 3, 2>>,
    <<"acon", 6, 3, 3, 2>>, <<"inv", 7, 3, 3, 2>>, <<"step", 7, 3, 3, 2>>, <<"next", 7, 3, 3, 2>>, <<"con", 7, 3, 3, 2>>,
    <<"acon", 7, 3, 3, 2>>, <<"step", 7, 3, 3, 2>>, <<"con", 7, 3, 3, 2>>, <<"acon", 7, 3, 3, 2>>, <<"step", 7, 3, 3, 2>>,
    <<"next", 7, 2, 3, 2>>, <<"con", 7, 2, 3, 2>>, <<"acon", 7, 2, 3, 2>>, <<"inv", 8, 2, 3, 2>>, <<"step", 8, 2, 3, 2>>,
    <<"con", 8, 3, 3, 2>>, <<"inv", 8, 3, 3, 2>>, <<"step", 8, 3, 3, 2>>, <<"next", 8, 2, 3, 3>>, <<"con", 8, 2, 3, 3>>,
    <<"acon", 8, 2, 3, 3>>, <<"step", 8, 2, 3, 3>>, <<"con", 8, 2, 3, 3>>, <<"inv", 8, 2, 3, 3>>, <<"step", 8, 2, 3, 3>>
    >>
Now == <<TLCGet("distinct"), TLCGet("queue"), TLCGet("diameter"), TLCGet("level")>>
Says(where) == LET n == TLCGet(1) IN Assert(Said[n] = <<where>> \o Now, <<n, where, Now>>) /\ TLCSet(1, n + 1)
ASSUME TLCSet(1, 1) /\ Says("assume")
Init == x \in 0..1 /\ y = 0 /\ Says("init")
Moves == (x' = x + 1 /\ y' = 0) \/ (x' = x + 2 /\ y' = 1)
Next == x < 4 /\ Says("next") /\ Moves
State == Says("inv")
Within == Says("con") /\ x < 5
Step == Says("acon")
Steps == [][Says("step")]_<<x, y>>

\* The same without a register.
Start == x \in 0..1 /\ y = 0
Go == x < 9 /\ Moves
Few == TLCGet("distinct") < 6
Short == TLCGet("queue") < 4
Shallow == TLCGet("diameter") < 4
Quick == TLCGet("duration") \in 0..1000
NotSix == TLCGet("distinct") # 6
Named(name) == TLCGet(name) < 6
Every == \A name \in {"distinct", "diameter"} : Named(name)
Unknown == x < 2 \/ TLCGet("nothing") = 0
Generated == TLCGet("generated") >= 0
====

---- MODULE Stats ----
\* `TLCGet("stats")` and `TLCGet("generated")` while the check goes on, and registers with names.
EXTENDS Naturals, Sequences, TLC
VARIABLES x
Said == <<
    <<"init", 0, 0, 1, 0, 0>>, <<"con", 0, 0, 1, 1, 1>>, <<"inv", 1, 1, 1, 1, 1>>, <<"con", 1, 1, 1, 2, 2>>,
    <<"inv", 2, 2, 1, 2, 2>>, <<"next", 2, 1, 1, 2, 2>>, <<"con", 2, 1, 1, 3, 2>>, <<"next", 2, 0, 1, 3, 2>>,
    <<"con", 2, 0, 1, 4, 2>>, <<"inv", 3, 0, 2, 4, 2>>, <<"next", 3, 0, 2, 4, 2>>, <<"con", 3, 0, 2, 5, 2>>,
    <<"inv", 4, 0, 3, 5, 2>>
    >>
Now == LET s == TLCGet("stats") IN <<s.distinct, s.queue, s.diameter, s.generated, s.initial>>
Says(where) == LET n == TLCGet("s:n") IN
    Assert(Said[n] = <<where>> \o Now /\ Now[4] = TLCGet("generated"), <<n, where, Now>>) /\ TLCSet("s:n", n + 1)
ASSUME TLCSet("s:n", 1)
Init == Says("init") /\ x \in 0..1
Next == x < 3 /\ Says("next") /\ x' = x + 1
State == Says("inv")
Within == Says("con")
Few == TLCGet("generated") < 4
Missing == x < 2 \/ TLCGet("s:other") = 1
Go == x < 9 /\ x' = x + 1
Start == x = 0

\* What is wrong with the state that `"exit"` was set at, and with its steps, is still found: TLC 1.7.4 passes over it.
Quit == x = 2 => TLCSet("exit", TRUE)
NotTwo == x # 2
Stuck == IF x = 2 THEN TLCSet("exit", TRUE) /\ FALSE ELSE x' = x + 1
Fails == IF x = 2 THEN TLCSet("exit", TRUE) /\ x' = "a" + 1 ELSE x' = x + 1
Two == x' = x + 1 \/ (x = 2 /\ x' = 9)
Later == (x = 3 => TLCSet("exit", TRUE)) /\ x # 9
Left == TLCGet("queue") = 1 /\ TLCGet("stats").queue = 1 /\ TLCGet("distinct") = 3
None == x \in {}
Zero == TLCGet("distinct") = 0 /\ TLCGet("diameter") = 1
====

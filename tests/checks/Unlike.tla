---- MODULE Unlike ----
\* Steps that a temporal property could rule out at a glance, where working it out is an error.
EXTENDS Integers, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
Turn == y' = 1 - y /\ UNCHANGED x
Name == y = 0 /\ x' = "s" /\ UNCHANGED y
Flip == x' = 1 - x /\ UNCHANGED y
Named == Init /\ [][Turn \/ Name]_<<y, x>> /\ WF_<<y, x>>(Turn)
Flipped == Init /\ [][(x = 0 /\ Turn) \/ Flip]_<<y, x>>
Turns == []<>(y = 1)
Turned == []<><<y' # y>>_x
Known == Head(IF x = 1 THEN <<>> ELSE <<1>>) > 0
Stays == <>[][Known /\ UNCHANGED x]_<<y, x>>
====

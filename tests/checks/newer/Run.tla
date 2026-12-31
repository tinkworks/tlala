---- MODULE Run ----
\* What TLC says of the run: these are checked with one worker.
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCGet("config").mode = "bfs" /\ TLCGet("config").worker \in Nat \ {0}
Init == x = 0
Next == x < 3 /\ x' = x + 1
Looks == TLCGet("config").deadlock
Not == ~TLCGet("config").deadlock \/ x < 2
\* By a name.
Config == TLCGet("config")
Named == LET c == Config IN ~c.deadlock /\ c.mode = "bfs"
====

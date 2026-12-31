---- MODULE Done ----
\* What a `POSTCONDITION` reads of a check that no register keeps to one thread.
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..2
Next == x < 5 /\ x' = x + 1
Names == <<TLCGet("queue"), TLCGet("distinct"), TLCGet("generated"), TLCGet("diameter")>> = <<0, 6, 8, 4>>
Stats == LET s == TLCGet("stats") IN <<s.queue, s.distinct, s.generated, s.diameter, s.initial>> = <<0, 6, 8, 4, 3>>
Left == TLCGet("queue") > 0
====

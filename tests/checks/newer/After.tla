---- MODULE After ----
\* `POSTCONDITION`: what is asked once every state is found, when `TLCGet` has the numbers of the whole check.
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(1, 0) /\ TLCSet("exit", FALSE)
Init == x \in 0..2 \/ x = 1
Next == x < 5 /\ \E d \in 1..2 : x' = x + d
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Below == x < 4
Counts == TLCSet(1, TLCGet(1) + 1)
Rises == <>(x > 4)
Falls == <>(x > 5)

Stats == LET s == TLCGet("stats") IN
    <<s.distinct, s.generated, s.initial, s.diameter, s.queue, s.worker>> = <<7, 14, 4, 3, 0, 0>> /\ s.duration \in Nat
Fields == DOMAIN TLCGet("stats") = {"queue", "distinct", "initial", "generated", "diameter", "duration", "worker"}
Names == <<TLCGet("distinct"), TLCGet("generated"), TLCGet("diameter"), TLCGet("queue")>> = <<7, 14, 3, 0>>
Level == TLCGet("level") = 0
Counted == TLCGet(1) = 7
Never == TLCGet("stats").distinct = 8
Odd == TLCGet("stats").distinct = "a"
Reads == x > 0
====

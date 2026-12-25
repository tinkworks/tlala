---- MODULE Toggle ----
\* Strong fairness is needed where weak fairness isn't enough: `Ring` is on and off again.
VARIABLES on, rung
vars == <<on, rung>>
Init == on = FALSE /\ rung = FALSE
Flip == on' = ~on /\ rung' = rung
Ring == on /\ ~rung /\ rung' = TRUE /\ on' = on
Next == Flip \/ Ring
Weak == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ WF_vars(Ring)
Strong == Init /\ [][Next]_vars /\ WF_vars(Flip) /\ SF_vars(Ring)
Rings == <>rung
Stays == [](rung => []rung)
====

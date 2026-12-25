---- MODULE Clock ----
\* Safety, action properties, constraints and deadlock on one small clock.
EXTENDS Naturals
CONSTANT N
VARIABLES hour, days
vars == <<hour, days>>
Init == hour = 0 /\ days = 0
Tick == hour < N - 1 /\ hour' = hour + 1 /\ UNCHANGED days
Midnight == hour = N - 1 /\ hour' = 0 /\ days' = (days + 1) % 3
Next == Tick \/ Midnight
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Unfair == Init /\ [][Next]_vars
Stops == Tick
InRange == hour \in 0..(N - 1) /\ days \in 0..2
Early == hour # 3
Forward == [][hour' = hour + 1 \/ hour' = 0]_hour
NeverBack == [][hour' > hour]_hour
Short == days < 1
StepShort == days' < 1
Often == []<>(hour = 0)
Leads == hour = 1 ~> hour = 2
Settles == <>[](days = 0)
Day == days = 0 ~> days = 1
Late == hour = N - 1
Asleep == ENABLED Tick <=> hour < N - 1
====

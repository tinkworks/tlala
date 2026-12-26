---- MODULE SettledLate ----
\* As Settled, where the spec doesn't say whether each variable has its value: it is known when the step is made.
EXTENDS Naturals
VARIABLES x, y
Fails == 1 \div 0 = 1
RECURSIVE Go(_), Both(_), Way(_), Start(_)
Go(n) == IF n = 0 THEN x' = 1 ELSE Go(n - 1)
Both(n) == IF n = 0 THEN y' = 0 /\ (x = x \/ Fails) ELSE Both(n - 1)
Way(n) == IF n = 0 THEN FALSE ELSE Way(n - 1) \/ x' = n
Start(n) == IF n = 0 THEN x = 1 ELSE Start(n - 1)
Init == x = 0 /\ y = 0
InitStart == Start(2) /\ y = 0 /\ (x = 1 \/ Fails)
Next == Go(1) /\ y' = y /\ (y = 0 \/ Fails)
NextInside == x' = 1 /\ Both(1)
NextEarly == Go(1) /\ (y = 0 \/ Fails) /\ y' = y
NextIf == (IF x = 0 THEN x' = 1 /\ y' = 0 ELSE x' = 0) /\ (y = 0 \/ x # 0 \/ Fails) /\ y' = 0
NextEach == \A i \in {0, 1} : (x' = 1 /\ y' = 0) \/ (i = 1 /\ Fails)
NextTwice == Go(1) /\ y' = 0 /\ Go(2) /\ \E i \in {0, 1, 2} : i = 0 \/ (i = 2 /\ Fails)
\* What follows such a step is asked again for each of its ways: the sets of a LET that can't be listed too.
NextLet == LET S == {n \in Nat : n > x} IN Way(2) /\ y' = 0 /\ 2 \in S
NextLets == LET S == {n \in Nat : n > x + 5}
                T == {n \in Nat : n >= x}
            IN  Way(2) /\ y' = 0 /\ IF x' = 1 THEN 2 \in S ELSE 2 \in T /\ 2 \in S
====

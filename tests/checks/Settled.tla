---- MODULE Settled ----
\* Once every variable has its value, TLC asks of the rest of an `Init` or an action only whether it holds: the
\* first part of an `\/` that does is enough, and the next may even fail.
EXTENDS Integers
VARIABLES x, y

Fails == 1 \div 0 = 1
Init == x \in {0, 1} /\ y = 0 /\ (y = 0 \/ Fails)
Flip == x' = 1 - x /\ UNCHANGED y
After == Flip /\ (y = 0 \/ Fails)
Within == \E i \in {0, 1} : x' = i /\ y' = 0 /\ \E j \in {1, 0} : j = 1
Before == (x = x \/ Fails) /\ Flip
Partly == (x' = x \/ TRUE) /\ (y' = 0 \/ Fails) /\ x' = x

Next == After \/ Within
NextBefore == Before
NextPartly == Partly
====

---- MODULE Fixed ----
\* What a config may put in place of a constant: TLC works it out before the first state, used or not.
EXTENDS Integers
CONSTANT C
VARIABLE x

D == 1
One == 1
State == x + 1
Step == x' = 1
Always == []TRUE
Fault == 1 \div 0
Above == {n \in Nat : n > 3}
All == Nat
Unread == LET a == x IN 1

Init == x = 0
Next == x' = 1 - x
Used == C = C /\ D = D
Has == 5 \in C
====

---- MODULE Counted ----
\* What registers hold depends on the order in which TLC, with one worker, works out the conditions, and on how often.
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCSet(1, 0) /\ TLCSet(2, FALSE)
Init == x = 0
Some == x \in 1..5
Next == x' = x + 1
Up == x < 3 /\ x' = x + 1
Tree == x' \in {2*x + 1, 2*x + 2}
Stay == UNCHANGED x
Count == TLCSet(1, TLCGet(1) + 1)
Few == Count /\ x < 3
Under == TLCGet(1) < 10
UnderThree == TLCGet(1) < 3
\* It is false only the first time.
Trip == x = 0 \/ TLCGet(2) \/ ~TLCSet(2, TRUE)
Steps == [][Trip]_x
Four == TLCGet(1) = 4
Counts == x < 3 /\ x' = x + 1 /\ Count
Fair == Init /\ [][Counts]_x /\ WF_x(Counts)
Small == x < 4
Rises == [][x' > x]_x
Three == TLCGet(1) = 3
====

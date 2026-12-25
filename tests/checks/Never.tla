---- MODULE Never ----
\* What has no variable in it says the same of every state. Where it is false TLC stops, as nothing would be checked.
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == x' = 1 - x
No == 1 = 2
None == x = 0 /\ No
Spec == Init /\ [][Next]_x
SpecNo == No /\ [][Next]_x
SpecNone == None /\ [][Next]_x
Odd == {}
====

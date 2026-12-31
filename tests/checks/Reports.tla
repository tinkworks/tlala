---- MODULE Reports ----
\* What `--coverage`, `--dot`, `--continue` and `--difftrace` say: actions that are used twice, never taken, or only a part of a
\* definition, states that a constraint leaves out, and errors in several states and steps.
EXTENDS Naturals
CONSTANT P
VARIABLES x, y, z
vars == <<x, y, z>>
Init == x \in {0, 1} /\ y = 0 /\ z = [p \in P |-> 0]
Up(p) == /\ x < 3
         /\ x' = x + 1
         /\ z' = [z EXCEPT ![p] = 1]
         /\ UNCHANGED y
Down == x > 0 /\ x' = x - 1 /\ UNCHANGED <<y, z>>
Dead == x > 9 /\ x' = 0 /\ UNCHANGED <<y, z>>
Both == \/ /\ y = 0 /\ y' = 1 /\ UNCHANGED <<x, z>>
        \/ /\ y = 1 /\ y' = 0 /\ x' = 0 /\ UNCHANGED z
Stay == x = 1 /\ UNCHANGED vars
Set(n) == n = 2 /\ x' = n /\ UNCHANGED <<y, z>>
Lost == x = 7 /\ UNCHANGED vars
Next == \/ \E p \in P : Up(p)
        \/ Down
        \/ Dead
        \/ Both
        \/ x = 3 /\ x' = 0 /\ UNCHANGED <<y, z>>
        \/ Down \/ Stay
        \/ \E n \in {x + 1} : Set(n) \/ Lost
Spec == Init /\ [][Next]_vars
Climb == x < 3 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Loop == Climb \/ (x = 3 /\ x' = 2 /\ UNCHANGED <<y, z>>)
Live == Init /\ [][Loop]_vars /\ WF_vars(Loop)
Small == x + y < 3
Low == x < 3
Flat == y = 0
Zero == x = 0
Ever == <>(x = 7)
NoDown == [][x' >= x]_vars
ZeroFirst == x = 0 /\ [][x' < 9]_vars
====

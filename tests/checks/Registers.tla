---- MODULE Registers ----
\* `TLCGet` in a definition without parameters: it is read again in each state, though no variable is in it.
EXTENDS Naturals, TLC
VARIABLE x
Count == TLCGet(1)
Through == Count + 0
Table[i \in {1}] == TLCGet(i)
Below(n) == n < 3
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 5 /\ x' = x + 1 /\ TLCSet(1, TLCGet(1) + 1)
Named == Count < 3
Twice == Through < 3
Function == Table[1] < 3
Argument == Below(Count)
Some == \E i \in 1..1 : TLCGet(i) >= 3
Quantified == ~Some
Inside == LET c == TLCGet(1) IN c < 3
Reset == TLCSet(1, 7)
Setting == x < 5 /\ x' = x + 1 /\ Reset
====

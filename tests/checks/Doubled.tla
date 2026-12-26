---- MODULE Doubled ----
\* Sets that can't be listed, each made of the one before it twice: what one holds is worked out once.
EXTENDS Naturals
VARIABLE x
D0 == {k \in Nat : k > 9}
D1 == D0 \cup D0
D2 == D1 \cup D1
D3 == D2 \cup D2
D4 == D3 \cup D3
D5 == D4 \cup D4
D6 == D5 \cup D5
D7 == D6 \cup D6
D8 == D7 \cup D7
D9 == D8 \cup D8
D10 == D9 \cup D9
D11 == D10 \cup D10
D12 == D11 \cup D11
D13 == D12 \cup D12
D14 == D13 \cup D13
D15 == D14 \cup D14
D16 == D15 \cup D15
D17 == D16 \cup D16
D18 == D17 \cup D17
D19 == D18 \cup D18
D20 == D19 \cup D19
RECURSIVE Doubles(_)
Doubles(n) == IF n = 0 THEN {k \in Nat : k > 9} ELSE LET s == Doubles(n - 1) IN s \cup s
Init == x = 0
Next == x < 2 /\ x' = x + 1
Named == x + 10 \in D20
Local == x + 10 \in Doubles(20)
====

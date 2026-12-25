---- MODULE Caught ----
\* An argument that fails, and is read for only some elements: what it had worked out is no part of the result.
EXTENDS Naturals, Sequences
VARIABLE x
f == [i \in {1, 2} |-> i * 10]
RECURSIVE F(_, _)
F(a, i) == IF i > 100 THEN F(a, i - 1) ELSE IF i \in {1, 2} THEN Len(a) + i ELSE i
RECURSIVE G(_, _)
G(a, i) == IF i > 100 THEN G(a, i - 1) ELSE IF i \in {1, 2} THEN a ELSE {i}
Map == {F(<<i, f[i]>>, i) : i \in 1..5}
Function == [i \in 1..5 |-> F(<<i + 20, f[i]>>, i)]
Tuple == <<7, F(<<30, f[x]>>, x), 8>>
Sets == [i \in 1..4 |-> G({i, 40, f[i]}, i)]
Filter == {i \in 1..5 : F(<<i, f[i]>>, i) > 3}
Init == x = 1
Next == x' = IF x = 5 THEN 1 ELSE x + 1
Right == /\ Map = {3, 4, 5}
         /\ Function = <<3, 4, 3, 4, 5>>
         /\ Tuple = <<7, IF x < 3 THEN x + 2 ELSE x, 8>>
         /\ Sets = <<{1, 40, 10}, {2, 40, 20}, {3}, {4}>>
         /\ Filter = {2, 4, 5}
====

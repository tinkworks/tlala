---- MODULE Lent ----
\* Sets that can't be listed, defined in a LET and first read in an argument of a recursive operator or function.
EXTENDS Naturals
VARIABLE x
---- MODULE Within ----
P == 3
====
INSTANCE Within
RECURSIVE F(_, _)
F(a, k) == IF k = 0 THEN a ELSE F(a, k - 1)
RECURSIVE In(_, _, _)
In(a, S, k) == IF k = 0 THEN a \in S ELSE In(a, S, k - 1)
Init == x = 6
Next == x < 9 /\ x' = x + 1
Passed == LET S == {n \in Nat : n > x}
              U == {n \in Nat : n < x}
          IN <<In(x + 1, S, 2), P \in U, P \in S>> = <<TRUE, TRUE, x = 9>>
Read == LET S == {n \in Nat : n > x}
            U == {n \in Nat : n < x}
        IN IF F(x + 1 \in S, 2) THEN P \in U /\ P \notin S ELSE FALSE
Function == LET S == {n \in Nat : n > x}
                U == {n \in Nat : n < x}
                f[k \in 0..3] == IF k = 0 THEN (IF x + 1 \in S THEN 0 ELSE 1) ELSE f[k - 1]
            IN <<f[2], P \in U, P \in S>> = <<0, TRUE, FALSE>>
Again == LET S == {n \in Nat : n > x - 1} IN In(x, S, 2) /\ x \in S
Many == \A i \in 1..200 : LET S == {n \in Nat : n > i}
                              U == {n \in S : n > x}
                          IN i \notin S /\ In(i + 10, S, 1) /\ i + 10 \in U
====

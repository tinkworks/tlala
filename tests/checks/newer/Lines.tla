---- MODULE Lines ----
\* A point that goes to and fro on lines: `PointOnLine` cuts toward zero, where its text rounds down.
EXTENDS Integers, SVG
VARIABLES at, to
At(a, b) == [x |-> a, y |-> b]
On(a, b, s) == PointOnLine(At(a, 0), At(b, 0), s).x

ASSUME PointOnLine(At(0, 10), At(7, 3), 2) = At(3, 6)
ASSUME PointOnLine(At(0, -5), At(-5, 0), 2) = At(-2, -2)
\* The sum is cut, not what is added: these are 2.5, -2.5, -0.5 and 0.5.
ASSUME On(5, 0, 2) = 2 /\ On(-5, 0, 2) = -2 /\ On(1, -2, 2) = 0 /\ On(-1, 2, 2) = 0
\* Whole numbers stay as they are.
ASSUME On(0, -6, 2) = -3 /\ On(-4, -4, 3) = -4 /\ On(-1, -7, 1) = -7
ASSUME On(0, 5, -2) = -2 /\ On(0, -5, -2) = 2 /\ On(-5, 0, -2) = -7 /\ On(0, 6, -3) = -2
ASSUME On(1, 2, 0) = 2147483647 /\ On(2, 1, 0) = -2147483647 - 1 /\ On(7, 7, 0) = 0
\* Between any two points it is the number nearest to 0 of the two around it, and the point itself where that is whole.
ASSUME \A a, b \in -6..6, s \in 1..4 :
    LET p == On(a, b, s) n == a * s + b - a
    IN  IF n < 0 THEN p * s >= n /\ (p - 1) * s < n ELSE p * s <= n /\ (p + 1) * s > n

Init == at = At(9, -9) /\ to = At(-9, 4)
Next == at' = PointOnLine(at, to, 2) /\ UNCHANGED to
Left == at.x > -5
Whole == PointOnLine(at, to, IF at.x > 0 THEN 2 ELSE at).x < 9
====

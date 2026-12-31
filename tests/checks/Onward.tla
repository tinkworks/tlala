---- MODULE Onward ----
\* Operators that pass themselves on, or each other, to one that uses itself: as a value, a step and an initial state.
EXTENDS Integers
VARIABLE x
RECURSIVE R(_, _), S(_)
R(T(_), n) == IF n = 0 THEN T(0) ELSE R(S, n - 1)
S(a) == IF a = 0 THEN x ELSE R(S, a - 1)
RECURSIVE D(_, _), G(_), H(_)
D(T(_), n) == IF n = 0 THEN T(0) ELSE D(T, n - 1)
G(a) == IF a = 0 THEN x ELSE D(H, a) + a
H(a) == IF a = 0 THEN 10 * x ELSE D(G, a) + 2 * a
RECURSIVE Q(_, _), P(_)
Q(T(_), n) == IF n = 0 THEN T(0) ELSE Q(P, n - 1)
P(a) == IF a = 0 THEN x' = (x + 1) % 3 ELSE Q(P, a - 1)
RECURSIVE A(_, _), B(_)
A(T(_), n) == IF n = 0 THEN T(0) ELSE A(B, n - 1)
B(a) == IF a = 0 THEN x \in {0, 2} ELSE A(B, a - 1) \/ x = a
I == INSTANCE OnwardIn WITH c <- 1
Init == x = 0
Start == B(4)
Next == x' = (x + 1) % 3
Step == P(2)
StepOf == I!P(2)
Same == S(2) = x
Few == S(3) < 2
Both == G(3) = 10 * x + 3 /\ H(3) = x + 6
BothFew == G(3) < 23
Can == ENABLED P(2) /\ ~ENABLED (P(1) /\ x' = x)
Of == I!S(2) = x + 1
Primed == [][S(2)' = x' /\ G(3)' = 10 * x' + 3 /\ P(3)]_x
PrimedFew == [][S(2)' # 2]_x
====

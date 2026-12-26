---- MODULE Stepping ----
\* Operators that use themselves, and infix ones, as steps and as initial states.
EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE Up(_), Pick(_), Even(_), Odd(_), Each(_, _), From(_), _ ++ _
Up(n) == IF n = 0 THEN FALSE ELSE (x < n /\ x' = n) \/ Up(n - 1)
Pick(S) == IF S = {} THEN UNCHANGED <<x, y>> ELSE \E s \in S : (x' = s /\ y' = Cardinality(S)) \/ (x > s /\ Pick(S \ {s}))
Even(n) == IF n = 0 THEN x' = 0 /\ y' = x ELSE x < 3 /\ Odd(n - 1)
Odd(n) == IF n = 0 THEN x' = 1 /\ y' = 0 ELSE Even(n - 1)
Each(T(_), n) == IF n = 0 THEN TRUE ELSE T(n) /\ Each(T, n - 1)
From(n) == IF n = 0 THEN y = x ELSE x \in 0..n /\ From(n - 1)
a ++ b == IF b = 0 THEN x' = a % 4 /\ y' = 0 ELSE (a + 1) ++ (b - 1)
v ** w == v' = w
Give(n) == IF n = 1 THEN x' \in 0..1 ELSE y' \in 1..2
J(v, c) == INSTANCE SteppingIn
Init == x = 0 /\ y = 0
InitFrom == From(2)
NextUp == Up(2) /\ y' = 1 - y
NextPick == Pick(0..3)
NextEven == Even(1) \/ Even(2) \/ Odd(2)
NextEach == Each(Give, 2)
NextLambda == \E k \in 0..1 : Each(LAMBDA n : IF n = 1 THEN x' = (n + k) % 3 ELSE y' = k, 2)
NextInfix == x ++ 2
NextOwn == x ** (1 - x) /\ y ** x
NextLet == \E k \in 1..2 : LET RECURSIVE Go(_)
                               Go(n) == IF n = 0 THEN x' = k ELSE (x + k < 4 /\ x' = x + k) \/ Go(n - 1)
                           IN  Go(2) /\ y' = k
NextIn == J(x, 3)!Up(2) /\ y' = 0
Stay == UNCHANGED <<x, y>>
Fair == Init /\ [][NextUp]_<<x, y>> /\ WF_<<x, y>>(NextUp)
Two == <>(x = 2)
CanUp == ENABLED Up(2)
OnlyOne == [][Up(1)]_x
====

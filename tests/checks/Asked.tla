---- MODULE Asked ----
\* Recursive operators with an ENABLED of what they are given: it has the argument as it is written, not its value in the step.
EXTENDS Naturals
VARIABLE x
---- MODULE Within ----
VARIABLE y
RECURSIVE Asks(_, _)
Asks(A, n) == IF n = 0 THEN ENABLED (A /\ y' = 5) ELSE Asks(A, n - 1)
====
J == INSTANCE Within WITH y <- x

RECURSIVE Can(_, _), CanLater(_, _), Cannot(_, _), CannotLater(_, _), Both(_, _), More(_, _, _), Joins(_, _), Turn(_, _), Turned(_, _)
RECURSIVE Outer(_, _), InLet(_, _), Two(_, _, _), Plain(_, _)
Can(A, n) == IF n = 0 THEN ENABLED A ELSE Can(A, n - 1)
CanLater(A, n) == IF n = 0 THEN ENABLED A /\ (x + 1)' > 0 ELSE CanLater(A, n - 1)
Cannot(A, n) == IF n = 0 THEN ~ENABLED A ELSE Cannot(A, n - 1)
CannotLater(A, n) == IF n = 0 THEN ~ENABLED A /\ (x + 1)' > 0 ELSE CannotLater(A, n - 1)
Both(A, n) == IF n = 0 THEN ENABLED A /\ ~A ELSE Both(A, n - 1)
More(A, k, n) == IF n = 0 THEN ENABLED (A /\ x' = k) ELSE More(A, k + 1, n - 1)
Joins(A, n) == IF n = 0 THEN ENABLED A ELSE Joins(A /\ x' = n, n - 1)
Turn(A, n) == IF n = 0 THEN ENABLED A ELSE Turned(A, n - 1)
Turned(A, n) == IF n = 0 THEN ~ENABLED A ELSE Turn(A, n - 1)
Outer(A, n) == IF n = 0 THEN Can(A, 1) ELSE Outer(A, n - 1)
InLet(A, n) == LET b == ENABLED A IN IF n = 0 THEN b ELSE InLet(A, n - 1)
Two(A, B, n) == IF n = 0 THEN ENABLED A /\ ~ENABLED (A /\ B) ELSE Two(B, A, n - 1)
\* Its argument is one value: the ENABLED says nothing of it.
Plain(A, n) == IF n = 0 THEN A /\ ENABLED (x' = 9) ELSE Plain(A, n - 1)
\* Too long to be copied to where it is used.
Long(A) == /\ x + 1 > 0 /\ x + 2 > 0 /\ x + 3 > 0 /\ x + 4 > 0 /\ x + 5 > 0 /\ x + 6 > 0 /\ x + 7 > 0 /\ x + 8 > 0
           /\ ENABLED A
Local(A, k) == LET RECURSIVE R(_, _)
                   R(B, n) == IF n = 0 THEN ENABLED (B /\ x' = k) ELSE R(B, n - 1)
               IN R(A, 2)
\* They give themselves an argument with primes and one without, in both orders.
Mixed(A, k) == LET RECURSIVE R(_, _)
                   R(B, n) == IF n = 0 THEN B \/ ENABLED (x' = 9) ELSE R(TRUE, n - 1) /\ R(x' = 1 - x, n - 1)
               IN R(A, k)
Swapped(A, k) == LET RECURSIVE R(_, _, _)
                     R(B, C, n) == IF n = 0 THEN ENABLED B /\ C ELSE R(C, B, n - 1)
                 IN R(A, TRUE, k)

\* Onward and OnwardNot pass themselves on, Ping and Pong each other, to one with an ENABLED of the other argument it is given.
RECURSIVE Hand(_, _, _), HandNot(_, _, _), Onward(_), OnwardNot(_), Ping(_), Pong(_)
Hand(T(_), A, n) == IF n = 0 THEN ENABLED A /\ T(0) ELSE Hand(T, A, n - 1)
HandNot(T(_), A, n) == IF n = 0 THEN ~ENABLED A /\ T(0) ELSE HandNot(T, A, n - 1)
Onward(a) == IF a = 0 THEN x < 2 ELSE Hand(Onward, x' = 5, a - 1)
OnwardNot(a) == IF a = 0 THEN x < 2 ELSE HandNot(OnwardNot, x' = 5, a - 1)
Ping(a) == IF a = 0 THEN x' = 1 - x ELSE Hand(Pong, x' = a, a)
Pong(a) == IF a = 0 THEN x < 2 ELSE Hand(Ping, x' = a /\ x' > 1, a)

Init == x = 0
Next == x' = 1 - x
Holds == [][/\ Can(x' = 5, 2) /\ CanLater(x' = 5, 2) /\ Both(x' = 5, 2) /\ More(x' = 5, 3, 2) /\ Joins(x' = 1, 1)
            /\ Turn(x' = 5, 2) /\ Outer(x' = 5, 2) /\ InLet(x' = 5, 2) /\ Two(x' = 5, x' = 6, 2) /\ Plain(x' = 1 - x, 2)
            /\ Long(x' = 5) /\ Local(x' = 5, 5) /\ J!Asks(x' = 5, 2) /\ Can(x' \in 4..5 /\ x' > 4, 2)
            /\ \E i \in 4..5 : Can(x' = i /\ i = 5, 2)
            /\ Mixed(x' = 1 - x, 2) /\ Swapped(x' = 5, 2)]_x
SwappedNot == [][Swapped(x' = 5, 1)]_x
StepMixed == LET RECURSIVE R(_, _)
                 R(B, n) == IF n = 0 THEN B ELSE R(TRUE, n - 1) /\ R(x' = 1 - x, n - 1)
             IN R(x' = 1 - x, 2)
StepEither == x < 6 /\ LET RECURSIVE R(_, _)
                           R(B, n) == IF n = 0 THEN B ELSE R(x' = n + 3, n - 1) \/ (R(TRUE, n - 1) /\ x' = n)
                       IN R(x' = 5, 2)
Small == x < 5
HoldsNot == [][Cannot(x' = 5, 2)]_x
HoldsNotLater == [][CannotLater(x' = 5, 2)]_x
PassedOn == [][Onward(2) /\ Ping(2) /\ Pong(2) /\ ~Pong(1)]_x
PassedOnNot == [][OnwardNot(2)]_x
Joined == [][Joins(x' = 1, 2)]_x
Step == x' = 1 - x /\ Can(x' = 5, 2)
StepNot == x' = 1 - x /\ Cannot(x' = 5, 2)
Zero == x = 0
====

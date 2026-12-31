---- MODULE Handed ----
\* Recursive operators that give themselves another operator than they were given, or an argument that is a step.
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
More(a) == a + 1
Most(a) == a + 2
To(k) == x' = k % 3

RECURSIVE Another(_, _), Swap(_, _, _), Built(_, _), Symbol(_, _), Uses(_, _), Fact(_), Fold(_, _, _), Doubled(_, _)
Another(T(_), n) == IF n = 0 THEN T(x) ELSE Another(Most, n - 1)
Swap(T(_), U(_), n) == IF n = 0 THEN T(x) ELSE Swap(U, T, n - 1)
Built(T(_), n) == IF n = 0 THEN T({x, 5}) ELSE Built(Cardinality, n - 1)
Symbol(T(_, _), n) == IF n = 0 THEN T({1}, {2}) ELSE Symbol(\cap, n - 1)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Uses(T(_), n) == IF n = 0 THEN T(3) ELSE Uses(Fact, n - 1)
Fold(T(_, _), b, s) == IF s = <<>> THEN b ELSE Fold(T, T(b, Head(s)), Tail(s))
Doubled(T(_), S) == IF S = {} THEN {} ELSE LET e == CHOOSE q \in S : TRUE IN {T(e)} \cup Doubled(LAMBDA a : a * 2, S \ {e})
Local(k) == LET RECURSIVE R(_, _)
                R(T(_), n) == IF n = 0 THEN T(x) ELSE R(LAMBDA a : a + k + x, n - 1)
            IN R(More, 2)
Values == /\ Another(More, 0) = x + 1 /\ Another(More, 3) = x + 2
          /\ Swap(More, Most, 0) = x + 1 /\ Swap(More, Most, 1) = x + 2 /\ Swap(More, Most, 2) = x + 1
          /\ Built(LAMBDA a : a, 0) = {x, 5} /\ Built(LAMBDA a : a, 2) = 2
          /\ Symbol(\cup, 0) = {1, 2} /\ Symbol(\cup, 1) = {}
          /\ Uses(More, 0) = 4 /\ Uses(More, 1) = 6
          /\ Fold(LAMBDA a, c : a + Fold(LAMBDA d, e : d + e + x, 0, <<c, c>>), 0, <<1, 2>>) = 6 + 4 * x
          /\ Cardinality(Doubled(LAMBDA a : a + 100, 1..4)) = 4
          /\ Local(7) = 7 + 2 * x
Wrong == Another(More, 3) = 2

\* The config has `Other` in place of `Same`, or `OtherSelf`, which uses itself too.
RECURSIVE Same(_, _), OtherSelf(_, _), Go(_, _)
Same(T(_), n) == IF n = 0 THEN T(x) ELSE Same(T, n - 1)
Other(T(_), n) == IF n = 0 THEN T(x) + 1 ELSE Same(T, n - 1)
OtherSelf(T(_), n) == IF n = 0 THEN T(x) + 1 ELSE IF n = 1 THEN OtherSelf(T, n - 1) ELSE Same(T, n - 1)
Each == Same(More, 3) = x + 2
Go(T(_), n) == IF n = 0 THEN T(0) ELSE Go(T, n - 1)
GoOther(T(_), n) == IF n = 0 THEN T(1) ELSE Go(T, n - 1)
GoOn == Go(To, 2)

\* A prime in the body, of what isn't a parameter.
RECURSIVE Later(_, _)
Later(a, n) == IF n = 0 THEN a = (1 - x)' ELSE Later(a, n - 1)
Turns == [][Later(x, 2)]_x
TurnsNot == [][Later(x + 1, 2)]_x
Next2 == Another(More, 2)' = x' + 2
Primed == [][Next2]_x

Init == x = 0
Next == x' = 1 - x
UnchangedX == UNCHANGED x

RECURSIVE Do(_, _), OrTo(_, _), New(_, _), And(_, _), Reads(_, _), Adds(_, _), Ops(_, _)
Do(A, n) == IF n = 0 THEN A ELSE Do(A, n - 1)
OrTo(A, n) == IF n = 0 THEN A ELSE OrTo(A \/ x' = n, n - 1)
New(A, n) == IF n = 0 THEN A ELSE A \/ New(x' = n + 3, n - 1)
And(A, n) == IF n = 0 THEN A /\ x' < 2 ELSE And(A, n - 1)
Reads(n, v) == IF n = 0 THEN x' = 1 - x /\ v = 1 - x ELSE Reads(n - 1, v)
Adds(n, v) == IF n = 0 THEN x' = 1 /\ v = 3 ELSE Adds(n - 1, v + 1)
Ops(T(_), n) == IF n = 0 THEN T(2) ELSE T(n) \/ Ops(LAMBDA a : x' = a + 2, n - 1)
Step == Do(x' = 1 - x, 2)
StepChoice == \E i \in 1..3 : Do(x' = i, 2)
StepIn == And(x' \in 0..4, 2)
StepOr == x < 5 /\ OrTo(x' = 5, 3)
StepNew == x < 4 /\ New(x' = 5, 3)
StepReads == Reads(2, x')
StepAdds == Adds(2, x')
StepOps == x < 3 /\ Ops(To, 2)
StepLet == LET RECURSIVE R(_, _)
               R(A, n) == IF n = 0 THEN A ELSE R(A \/ x' = n, n - 1)
           IN x < 3 /\ R(x' = 1 - x, 3)
StepLetOps == \E k \in 1..2 : LET RECURSIVE R(_, _)
                                  R(T(_), n) == IF n = 0 THEN T(2) ELSE T(n + 3) \/ R(LAMBDA a : x' = a + k, n - 1)
                              IN x < 3 /\ R(LAMBDA a : x' = a, 3)
Can == ENABLED Do(x' = 1 /\ x = 0, 2)

RECURSIVE Begin(_, _), BeginReads(_, _)
Begin(A, n) == IF n = 0 THEN A ELSE Begin(A \/ x = n, n - 1)
BeginReads(n, v) == IF n = 0 THEN x \in {0, 1} /\ v < 1 ELSE BeginReads(n - 1, v)
InitOr == Begin(x = 0, 2)
InitReads == BeginReads(2, x)
Id(A) == A
InitArgument == Id(x = 0 \/ x = 3) /\ Id(x < 5 \/ x = 3)
====

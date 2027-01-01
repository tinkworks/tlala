---- MODULE AroundEachOther ----
\* Definitions that use each other, around a nested module that is instanced with an argument for the constant `c`. They don't
\* read that, so each is the same there as in this module.
EXTENDS Naturals, AroundEachOtherCon
CONSTANTS d, e, H(_)
VARIABLE x
Four == 4
Plus(a) == a + 1
RECURSIVE R(_), S(_)
R(n) == IF n = 0 THEN 7 ELSE S(n - 1)
S(n) == IF n = 0 THEN 8 ELSE R(n - 1)
\* Of other constants, which the config gives a value or puts a definition in place of, and of the state.
RECURSIVE Of(_), And(_)
Of(n) == IF n = 0 THEN <<d, e, H(1), x>> ELSE And(n - 1)
And(n) == IF n = 0 THEN <<>> ELSE Of(n - 1)
\* One that reads `c` uses them.
Beside(a) == <<c, R(a)>>
\* Given to an operator.
Twice(F(_)) == F(F(0))
\* Of an instance that has another constant for its own, or a value.
---- MODULE Lib ----
EXTENDS Naturals
CONSTANT k
RECURSIVE Up(_), Down(_)
Up(n) == IF n = 0 THEN k ELSE Down(n - 1)
Down(n) == IF n = 0 THEN 8 ELSE Up(n - 1)
====
I == INSTANCE Lib WITH k <- d + 1
INSTANCE Lib WITH k <- 3
\* As a step, and in an `ENABLED`.
RECURSIVE Go(_), Stay(_)
Go(n) == IF n = 0 THEN x' = (x + 1) % 3 ELSE Stay(n - 1)
Stay(n) == IF n = 0 THEN x' = x ELSE Go(n - 1)
---- MODULE Nested ----
EXTENDS Naturals, AroundEachOtherCon
Sum == R(2) + c
Others == <<Of(2), c>>
Uses == Beside(3)
Given == <<Twice(R), c>>
Copied == <<I!Up(2), I!Down(2), Up(2), Down(2), c>>
Step == c = 5 /\ Go(2)
Can == ENABLED Step
---- MODULE Deep ----
EXTENDS AroundEachOtherCon
Got == <<R(2), c>>
====
D == INSTANCE Deep WITH c <- c + 10
Further == D!Got
====
P(z) == INSTANCE Nested WITH c <- z
Init == x = 0
Next == P(5)!Step
Values == \A i \in {1, 5} : P(i)!Sum = 7 + i
Constants == \A i \in {1, 5} : P(i)!Others = <<<<4, 4, 2, x>>, i>>
Reads == \A i \in {1, 5} : P(i)!Uses = <<i, 8>>
Passed == \A i \in {1, 5} : P(i)!Given = <<8, i>>
Instances == \A i \in {1, 5} : P(i)!Copied = <<5, 8, 3, 8, i>>
Enabled == P(5)!Can /\ ~P(1)!Can
Inside == \A i \in {1, 5} : P(i)!Further = <<7, i + 10>>
====

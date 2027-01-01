---- MODULE ScopeFails ----
\* A definition that TLC can't work out before the first state, as it has no value with the spec's constant, is worked out
\* where it is used: with what the instance has there. What has a value with the spec's constant keeps it.
EXTENDS ScopeConsts, Naturals, Sequences
VARIABLE x
D == 12 \div c
Kept0 == c
Uses == <<D, Kept0, c>>
InLet == LET y == D IN <<y, c>>
With(a) == <<a, D>>
Fun[i \in {1}] == 12 \div c
Listed == <<[i \in {1, 2} |-> D + i], {i \in {1, 2, 9} : i < D}, c>>
Chosen == CHOOSE i \in {2, 4, 6} : i = c
Cased == CASE c = 4 -> 1
IsThree == D = 3
UpTo == 1..D
Read(F(_)) == F(1)
RECURSIVE Times(_, _)
Times(a, n) == IF n = 0 THEN a ELSE Times(a, n - 1)
\* A function that uses itself has a value for TLC, which works out only what it is applied to.
Down[i \in 0..2] == IF i = 0 THEN c ELSE Down[i - 1]
Both == <<Down[2], D>>
---- MODULE Later ----
Waits == c
====
INSTANCE Later
Reads == <<Waits, D>>
---- MODULE Mid ----
EXTENDS ScopeConsts, Naturals
VARIABLE y
G == D
Got == <<D, Uses, InLet, With(5), Fun[1], Fun>>
Sets == <<Listed, Chosen, Cased>>
Given == <<Read(LAMBDA a : a + D), Times(D, 2), Both, Reads>>
Step == IsThree /\ y' \in UpTo
Next4 == y' = D + 1
Same == UNCHANGED <<D, y>>
---- MODULE In ----
EXTENDS ScopeConsts, Naturals
Inner == <<D, G, c>>
====
K == INSTANCE In WITH c <- c + 2
Deep == <<K!Inner, D>>
====
J == INSTANCE Mid WITH c <- 4, y <- x
\* Read with a variable for the constant, it is no constant.
---- MODULE One ----
EXTENDS ScopeConsts
G == D
====
V == INSTANCE One WITH c <- x
P(p) == INSTANCE One WITH c <- p
Init == x = 1
Next == J!Step \/ J!Next4 \/ J!Same
Moves == x \in 1..4 /\ J!G = 3
Got == J!Got = <<3, <<3, 0, 4>>, <<3, 4>>, <<5, 3>>, 3, <<3>>>>
Sets == J!Sets = <<<<<<4, 5>>, {1, 2}, 4>>, 4, 1>>
Given == J!Given = <<4, 3, <<0, 3>>, <<0, 3>>>>
Deep == J!Deep = <<<<2, 2, 6>>, 3>>
Varies == V!G = 12 \div x /\ <<P(4)!G, P(6)!G, P(x)!G>> = <<3, 2, 12 \div x>>
Changes == [][V!G' = 12 \div x']_x
NotThree == <<J!G, x>> # <<3, 1>>
====

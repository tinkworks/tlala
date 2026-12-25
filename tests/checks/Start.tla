---- MODULE Start ----
\* An `Init` whose definitions and arguments read a variable that it gives several values.
EXTENDS Naturals, FiniteSets
VARIABLES x, y
vars == <<x, y>>
Let == LET s == x + 1 IN x \in {1, 2} /\ y = s
LetTwice == LET s == x + 1
                t == s * 2
            IN x \in {1, 2} /\ y = t - s
F(a) == x \in {1, 2} /\ y = a
Argument == F(x + 1)
G(a) == LET s == a + 1 IN x \in {1, 2} /\ y = s
Both == G(x)
Recursive == LET RECURSIVE Sum(_)
                 Sum(n) == IF n = 0 THEN x ELSE 1 + Sum(n - 1)
                 s == Sum(1)
             IN x \in {1, 2} /\ y = s
Bound == LET f[i \in 0..x] == i + 1
             s == Cardinality(DOMAIN f)
         IN x \in {1, 2} /\ y = s
Next == UNCHANGED vars
After == y = x + 1
AfterTwo == y = x + 1 /\ x < 2
====

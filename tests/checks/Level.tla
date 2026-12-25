---- MODULE Level ----
\* Definitions that read a variable, or a next value, only in a function's bound or through definitions that
\* call each other: they aren't constants, and a `LET` can't keep them from one next state to another.
EXTENDS Naturals, FiniteSets
VARIABLES x, y
f[i \in 1..x] == i
Inside == LET g[i \in 1..x] == i IN DOMAIN g
r[i \in 0..x] == IF i = 0 THEN 0 ELSE r[i - 1] + 1
RECURSIVE A(_), B(_)
B(n) == IF n = 0 THEN 0 ELSE A(n - 1)
A(n) == IF n = 0 THEN x ELSE B(n - 1)
a0 == A(0)
b1 == B(1)
RECURSIVE C(_), D(_), E(_)
C(n) == IF n = 0 THEN 0 ELSE D(n - 1)
D(n) == IF n = 0 THEN 0 ELSE C(n - 1) + E(n - 1)
E(n) == IF n = 0 THEN x ELSE D(n - 1)
c2 == C(2)
d1 == D(1)
e0 == E(0)
Init == x = 1 /\ y = 1
Next == x < 4 /\ x' = x + 1 /\ y' = y
BoundFew == Cardinality(DOMAIN f) < 3
InsideFew == Cardinality(Inside) < 3
RecursiveFew == Cardinality(DOMAIN r) < 4
Same == a0 = x /\ b1 = x
CycleFew == a0 = a0 /\ b1 < 3
ThreeSame == c2 = x /\ d1 = x /\ e0 = x
ThreeFew == e0 = e0 /\ d1 = d1 /\ c2 < 3

\* `-a` is a use of `-.`, which reads a variable here.
-. a == a + x
minus == -0
MinusFew == minus < 3

LetNext == LET g[i \in 1..x'] == i
           IN x' \in {1, 2} /\ y' = Cardinality(DOMAIN g)
KeptNext == LET g[i \in 1..x'] == i
                s == Cardinality(DOMAIN g)
            IN x' \in {1, 2} /\ y' = s
RecursiveNext == LET g[i \in 1..x'] == IF i = 1 THEN 1 ELSE g[i - 1] + 1
                     s == Cardinality(DOMAIN g)
                 IN x' \in {1, 2} /\ y' = s
Put(s) == x' \in {1, 2} /\ y' = Cardinality(s)
ArgumentNext == LET g[i \in 1..x'] == IF i = 1 THEN 1 ELSE g[i - 1] + 1
                IN Put(DOMAIN g)
Follows == y = x
====

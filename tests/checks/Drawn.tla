---- MODULE Drawn ----
\* What a simulation draws from: how TLC takes `Next` apart into actions, and the order of the steps of each.
EXTENDS Naturals, FiniteSets, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..3 /\ y \in {0, 5}
In == INSTANCE DrawnIn WITH Top <- 9, v <- x

Add(n) == x + n < 20 /\ x' = x + n /\ y' = (y + n) % 7
Back == x > 5 /\ x' = x - 3 /\ UNCHANGED y
\* Ways that are actions of their own, one in the other.
Ways == Back \/ \E n \in {2, 5, 7} : Add(n) \/ (n > y /\ x' = n /\ y' = n - 1)
\* A set that a state says: one action. So is a use with an argument that reads a variable.
Reads == Back \/ (\E n \in 0..y : Add(n + 1)) \/ Add(y) \/ Add(1)
\* Two names at once: the first changes the fastest.
Pairs == \E n \in 1..3, m \in {0, 4} : (x < 9 /\ x' = x + n /\ y' = m) \/ (x >= 9 /\ x' = n /\ y' = m)
PairsIn == x < 12 /\ \E n \in 1..3, m \in {0, 4}, k \in 0..1 : x' = ((x + n * m) % 12) + k /\ y' = m + k
Subsets == \E s \in SUBSET (1..3) : (x + Cardinality(s)) % 4 # 1 /\ x' = (x + Cardinality(s)) % 9 /\ y' = Cardinality({n \in s : n > x})
Let == LET top == 3 IN \/ \E n \in 1..top : Add(n)
                       \/ LET most == y IN Back \/ (x <= most /\ x' = most + 1 /\ y' = 0)
Inside == (In!Any /\ UNCHANGED y) \/ (x > 4 /\ x' = 0 /\ y' = (y + 1) % 5)
Alone == In!Any /\ UNCHANGED y
Stops == x < 9 /\ \E n \in 1..3 : Add(n)

Low == x < 19
Unlike == x # y + 11
Shallow == TLCGet("level") < 6
Short == TLCGet("level") < 5
Near == x' < x + 6
Falls == [][x' > x - 3]_vars
Rises == Init /\ [][Ways]_vars /\ WF_vars(Ways)
Again == []<>(x > 5)
====

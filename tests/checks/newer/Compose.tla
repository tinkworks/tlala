---- MODULE Compose ----
\* Two steps as one: the second reads the state that the first leads to.
EXTENDS Integers, TLC
VARIABLES x, y
ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot") = "true"
ASSUME TLCSet(1, 1)
Init == x = 0 /\ y = 0
Add(n) == x' = x + n /\ y' = y
Double == x' = 2 * x /\ y' = (y + 1) % 3
Swap == x' = y /\ y' = x
Either == \/ x' = x + 1 /\ UNCHANGED y
          \/ x > 3 /\ x' = 0 /\ y' \in {0, x}
Next == \E n \in 1..3 : x < 10 /\ Add(n) \cdot Double
\* From the left: the one of the last begins where both before it end.
Chain == \/ x < 10 /\ Add(1) \cdot Double \cdot Swap
         \/ x < 10 /\ Add(2)
\* `x` is as it was where the second is tried, but not where the first is done.
Never == \/ x < 3 /\ Add(1)
         \/ Add(1) \cdot (x = 3 /\ Double)
         \/ Add(1) \cdot (x = 0 /\ Double)
Ways == x < 6 /\ Either \cdot (Either \/ Swap)
\* What an argument, a LET and a bound say, in both.
Step(n) == LET m == n + 1 IN (\E k \in 1..n : Add(k)) \cdot (LET d == x + m IN x' = d % 7 /\ y' = n)
Named == Step(1) \/ Step(2)
\* An argument that reads a register has no value yet where the second uses it, as a part of the step or in an ENABLED: it is
\* asked there, of the state in the middle.
Part(t) == Add(1) \cdot (t /\ Double)
Can(t) == Add(1) \cdot ((ENABLED (t /\ x' = 0 /\ y' = 0)) /\ Double)
Parts == x < 10 /\ Part(TLCGet(1) = 1 /\ x % 2 = 1)
Cans == x < 10 /\ Can(TLCGet(1) = 1 /\ x % 2 = 1)
\* The condition that is asked of the step is of its two ends.
Up == [][x' >= x]_x
NotEight == x # 8
====

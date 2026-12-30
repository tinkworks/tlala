---- MODULE RandomOnce ----
\* What is random in Next. TLC takes Next apart before the first state: through \/, \E, LET and definitions, as far as
\* their arguments and sets are constants. These it works out there, once for all steps; the rest in each step. From so
\* many the same twice is one in a million.
EXTENDS Integers, FiniteSets, Randomization, TLC
VARIABLES n, got
R == 1..1000000
Init == n = 0 /\ got = {}
Take(x) == n < 4 /\ n' = n + 1 /\ got' = got \cup {x}
Two(x, y) == n < 4 /\ n' = n + 1 /\ got' = got \cup {x, y}
Outer(x) == Take(x)
Off(x) == n = 9 /\ x = x /\ UNCHANGED <<n, got>>
F(x) == RandomElement(R)
\* Once for all steps.
Argument == Take(RandomElement(R))
Way == Off(1) \/ Outer(RandomElement(R))
Set == \E x \in {RandomElement(R)} : Take(x)
Subset == \E x \in RandomSubset(1, R) : Take(x)
Tuple == \E <<a, b>> \in {<<RandomElement(R), 1>>} : Take(a)
Passed == Take(F(1))
Defined == LET r == RandomElement(R) IN Take(r)
Local == LET A(x) == Take(x) IN A(RandomElement(R))
Both == \E x, y \in RandomSubset(1, R) : Two(x, y)
\* One for each y, and for each use.
Each == \E y \in 1..2 : \E x \in {RandomElement(R)} : Take(x)
EachArgument == \E y \in 1..2 : Take(RandomElement(R))
Uses == Two(RandomElement(R), RandomElement(R))
\* In each step: Next isn't taken apart there.
Conjunct == TRUE /\ Take(RandomElement(R))
Chosen == IF TRUE THEN Take(RandomElement(R)) ELSE FALSE
Beside == Two(RandomElement(R), n - n)
Behind == \E y \in {n} : \E x \in {RandomElement(R)} : Take(x)
Body == n < 4 /\ n' = n + 1 /\ got' = got \cup {RandomElement(R)}
\* A definition that is a constant is the same everywhere, as a condition too.
Yes == RandomElement(1..1000000) <= 500000
Only(x) == n < 20 /\ n' = n + 1 /\ got' = got \cup {x}
Condition == \/ Yes /\ Only(1)
             \/ ~Yes /\ Only(2)
\* One that sets a register isn't: that is done at each use.
Reset == TLCSet(1, 5)
Sets == Reset /\ Take(TLCGet(1)) /\ TLCSet(1, 9)
SetsValue == Take(IF Reset THEN TLCGet(1) ELSE 0) /\ TLCSet(1, 9)
\* A set that isn't written out is the same too, each time that something is looked for in it.
Looked(S) == \E x \in {{1} \cup (3..12), {2} \cup (3..12)} : x \in S /\ Only(x)
Few == {y \in SUBSET ({RandomElement(1..2)} \cup (3..12)) : 3 \in y}
Filter == Looked({y \in SUBSET ({RandomElement(1..2)} \cup (3..12)) : 3 \in y})
FilterDefined == Looked(Few)
\* A random set that can't be written out is still there to be looked in.
Naturals == {x \in Nat : x >= RandomElement(1..1)}
Unlisted == Take(1) /\ 1 \in Naturals
Large == {x \in SUBSET (1..30) : RandomElement(1..1) \in x}
UnlistedLarge == Take(1) /\ {1} \in Large
Among == n + 1 \in Naturals
\* What sets a register as an invariant, a view or a constraint.
Unkept == TLCSet(1, 0) /\ FALSE
Kept == TLCSet(1, 0)
Plain == Take(1)
One == Cardinality(got) <= 1
AtMostTwo == Cardinality(got) <= 2
====

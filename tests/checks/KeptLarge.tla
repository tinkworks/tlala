------------------------------ MODULE KeptLarge ------------------------------
\* Filters of more subsets than can be listed, though few or none pass: a value is asked of `SUBSET S` first.
EXTENDS Integers, FiniteSets
CONSTANT m
VARIABLES x, got

Pairs == {E \in SUBSET (1..30) : E \subseteq 1..2 /\ Cardinality(E) = 2}
Nothing == {E \in SUBSET (1..30) : {31} \subseteq E}
Pairs2 == {E \in SUBSET (1..30) : E \subseteq 1..2}
\* 2^20 pass, and none is made.
Many == {E \in SUBSET ((1..5) \X (1..5)) : \A e \in E : e[1] # e[2]}
Big == {E \in SUBSET (1..30) : E \subseteq 1..24}
\* Filters of these: each asks the one that it is of. The test fails for `{}`, which isn't asked about.
Halves == {F \in Pairs2 : 2 \div Cardinality(F) = 1}
Some == {F \in Big : F # {}}
All == {F \in Nothing : TRUE}
\* The test of a small one fails, in a loop in a loop: it is asked once.
RECURSIVE Deep(_)
Deep(n) == \E E \in {F \in SUBSET (1..3) : F \subseteq 1..n /\ (IF n = 0 THEN 1 \div n = 1 ELSE Deep(n - 1))} : E # {9}
\* The same where it is a bound that fails.
RECURSIVE DeepBound(_)
DeepBound(n) == \E E \in {F \in SUBSET (1..3) :
                          F \subseteq (IF n = 0 THEN {1 \div n} ELSE IF DeepBound(n - 1) THEN {1} ELSE {2})} : E # {9}
RECURSIVE DeepEach(_)
DeepEach(n) == \E E \in {F \in SUBSET (1..3) : \A y \in F : IF n = 0 THEN 1 \div n = 1 ELSE DeepEach(n - 1)} : E = {1, 2, 3}
\* It ends only because the first part keeps the second from being asked about `n` and more.
RECURSIVE Good(_)
Good(n) == {E \in SUBSET (1..3) : E \subseteq 1..(n - 1) /\ \A y \in E : Good(y)} # {}
\* The same, where what comes back is in an argument: a set that isn't written out.
RECURSIVE Few(_, _), GoodSet(_)
Few(d, n) == IF n > 9 THEN Few(d, 9)
             ELSE {E \in SUBSET (1..3) : E \subseteq 1..(n - 1) /\ \A y \in E : y \in d} # {}
GoodSet(n) == Few({k \in Nat : GoodSet(k)}, n)
AllIn(d) == \E E \in {F \in SUBSET (1..3) : \A y \in F : y \in d} : E = {1, 2, 3}
RECURSIVE Chain(_, _)
Chain(d, n) == IF n = 0 THEN AllIn(d) ELSE Chain({k \in Nat : AllIn(d)}, n - 1)
Init == x = {} /\ got = {}
Next == \/ \E i \in 1..3 : i \notin x /\ x' = x \cup {i} /\ got' = got
        \/ \E i, j \in 1..2 : i # j /\ got' = got \cup {<<i, j>>} /\ x' = x

Asked == /\ (x \in Pairs) = (x = {1, 2})
         /\ x \notin Nothing
         /\ got \in Many
         /\ {<<1, 1>>} \notin Many
         /\ got \in {E \in SUBSET ((1..5) \X (1..5)) : got \subseteq E /\ \A e \in E : e[1] # e[2]}
Inside == /\ {1, 2} \in Halves
          /\ {1} \in Some
          /\ {1} \in {E \in SUBSET {n \in Nat : n > 0} : E \subseteq 1..3}
          /\ x \in {{}} \cup {E \in SUBSET {n \in Nat : n > 0} : E \subseteq 1..3}
\* `SUBSET (1..30)` can't be asked about these.
Model == m \notin Pairs
Texts == {"a"} \notin Pairs
Number == 5 \notin Nothing
\* What is asked about each element is only asked about those of the first two: 1000 would take too long.
Cheap == Cardinality({E \in SUBSET {1, 2, 1000} : E \subseteq {1, 2} /\ \A y \in E : \A a, b, c, d \in 1..y : a + b + c + d > 0}) = 4
Costly(y) == \A a, b, c, d \in 1..y : a + b + c + d > 0
\* These read `x` so that TLC doesn't work them out for every config. `{}` passes, and nothing else is looked at.
First == x = x /\ \E F \in {E \in SUBSET {1, 2, 1000} : \A y \in E : Costly(y)} : TRUE
\* `{}` fails first.
FirstFails == x = x /\ \E F \in {E \in SUBSET {1, 2, 1000} : (\A y \in E : Costly(y)) /\ 2 \div Cardinality(E) = 1} : TRUE
\* What is tried early may fail, and isn't needed: going through `Big` twice there would take forever.
Unneeded == \E s \in SUBSET (1..3) : \A y \in s : \A E, F \in Big : E \cup F # {y} \cup x
RECURSIVE Pick(_, _)
Pick(n, a) == IF n = 0 THEN TRUE ELSE Pick(n - 1, a)
Unread == Pick(IF x = {} THEN 0 ELSE 1, \A E, F \in Big : E \cup F # {99} \cup x)
Never == \/ Next
         \/ x = {100} /\ \E i \in {n \in 1..3 : \A E, F \in Big : E \cup F # {n, 99}} : x' = {i} /\ got' = got
\* In `Init` such filters are gone through, but not where it isn't needed.
Early == Init /\ Unneeded /\ Unread
\* The state with `{1}` breaks the first, and another of its level can't be asked the second in time.
Safe == x # {1}
Rare == x = {3} => \A E, F \in Big : E \cup F # {99} \cup x
Twice == 5 \notin All
Fails == Deep(40)
FailsBound == DeepBound(40)
FailsEach == DeepEach(40)
Ends == Good(3)
EndsSet == GoodSet(3)
FailsChain == Chain({k \in Nat : 1 \div (k - k) = 1}, 40)
Changing == 5 \notin {E \in SUBSET (1..30) : x \subseteq E /\ E \subseteq x}
=============================================================================

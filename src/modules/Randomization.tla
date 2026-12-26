---- MODULE Randomization ----
\* Sets chosen at random, as TLC's own code for this module chooses them, though not the same ones.
LOCAL INSTANCE Naturals
LOCAL INSTANCE FiniteSets
LOCAL INSTANCE TLC

LOCAL IsCount(k) == k \in Nat
LOCAL Check(holds, what) == Assert(holds, what)

\* Any such set. tlala has code for this one, which chooses at random and doesn't list a large `S`: src/modules.rs.
LOCAL RandomPick(k, S) == CHOOSE T \in SUBSET S : Cardinality(T) = IF k < Cardinality(S) THEN k ELSE Cardinality(S)

\* `k` elements of `S`, or all if it has fewer.
RandomSubset(k, S) ==
    IF Check(IsCount(k), "The first argument of RandomSubset should be a nonnegative integer")
       /\ Check(IsFiniteSet(S), "The second argument of RandomSubset should be a finite set")
    THEN RandomPick(k, S) ELSE {}

\* `k` times a subset of `S` with each element in it `n` times in `Cardinality(S)`; the same one may come twice.
RandomSetOfSubsets(k, n, S) ==
    IF Check(IsFiniteSet(S), "The third argument of RandomSetOfSubsets should be a finite set")
       /\ Check(n \in 0..Cardinality(S), "The second argument of RandomSetOfSubsets should be an integer in 0..Cardinality(S)")
       /\ Check(k \in Nat /\ (Cardinality(S) > 30 \/ k <= 2 ^ Cardinality(S)),
                "The first argument of RandomSetOfSubsets should be a nonnegative integer, and not more than the subsets of S")
    THEN {{x \in S : RandomElement(1..Cardinality(S)) <= n} : i \in 1..k} ELSE {}

TestRandomSetOfSubsets(k, n, S) == [i \in 1..5 |-> Cardinality(RandomSetOfSubsets(k, n, S))]
====

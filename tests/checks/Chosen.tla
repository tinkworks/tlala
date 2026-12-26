---- MODULE Chosen ----
\* The module `Randomization`: what holds of its sets whichever are chosen.
EXTENDS Naturals, FiniteSets, Randomization
VARIABLES s, n
S == 1..6
Three == RandomSubset(3, S)
ASSUME /\ Cardinality(RandomSubset(3, S)) = 3 /\ RandomSubset(3, S) \subseteq S
       /\ RandomSubset(0, S) = {} /\ RandomSubset(6, S) = S /\ RandomSubset(9, S) = S /\ RandomSubset(0, {}) = {}
       /\ \A f \in RandomSubset(2, [1..2 -> S]) : f \in [1..2 -> S]
ASSUME /\ RandomSetOfSubsets(4, 2, S) \subseteq SUBSET S /\ Cardinality(RandomSetOfSubsets(4, 2, S)) \in 1..4
       /\ RandomSetOfSubsets(0, 2, S) = {} /\ RandomSetOfSubsets(3, 0, S) = {{}} /\ RandomSetOfSubsets(3, 6, S) = {S}
       /\ \A i \in 1..5 : TestRandomSetOfSubsets(9, 3, S)[i] \in 1..9
Init == s \in RandomSubset(5, SUBSET S) /\ n = 0
InitThree == s = Three /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ UNCHANGED s
NextThree == n < 3 /\ n' = n + 1 /\ s' = Three
Fits == s \subseteq S
IsThree == s = Three
TooMany == RandomSetOfSubsets(3, 7, S) # {}
NotFinite == RandomSubset(3, Nat) # {}
====

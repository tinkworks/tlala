---- MODULE Boxes ----
\* `[A]_v` of steps that change `v`, that don't, and that give it what can't be compared with what it was: TLC asks `A` first.
EXTENDS Naturals
VARIABLES n, m, k
vars == <<n, m, k>>
Init == n = 0 /\ m = 1 /\ k = 0
Count == n < 3 /\ n' = n + 1 /\ UNCHANGED <<m, k>>
Name == n = 3 /\ m' = "a" /\ UNCHANGED <<n, k>>
Turn == k' = 1 - k /\ UNCHANGED <<n, m>>
Spec == Init /\ [][Count \/ Name \/ Turn]_vars
\* `A` holds of the step after which `m` can't be compared with what it was, so that isn't asked.
Grows == [][n' >= n]_vars
\* `A` doesn't hold of it, so it is: an error.
Counts == [][n' = n + 1 \/ k' # k]_vars
\* `A` doesn't hold of steps that leave `v` as it is, which is no mistake.
CountsOnly == [][n' = n + 1]_n
\* `A` holds of some steps that change `v`.
NeverThree == [][n' < 3]_<<n, k>>
\* `A` is an error itself, of a step that changes `v` and of one that doesn't.
Names == [][m' = "a" => m' > m]_vars
NamesApart == [][m' = "a" => m' > m]_n
\* Written out, the comparison comes first.
Written == [][(m' = m) \/ n' >= n]_vars
\* The same as a constraint, of as many parts as `[A]_v` has.
Constrained == m' = m \/ n' >= n \/ k' = k
====

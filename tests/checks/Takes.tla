---- MODULE Takes ----
\* Fairness of actions that are parts of `Next`, so the search itself finds which steps are of them: each has to be told from the
\* others, by its arguments and its instance too.
EXTENDS Naturals
VARIABLES n, m
vars == <<n, m>>
---- MODULE Of ----
EXTENDS Naturals
CONSTANT K
VARIABLES n, m
Up == n' = (n + K) % 4 /\ m' = K
====
A == INSTANCE Of WITH K <- 1
B == INSTANCE Of WITH K <- 2
Init == n = 0 /\ m = 1
Add(k) == n' = (n + k) % 4 /\ m' = k
\* The same step as one of `Add`.
Jump == n' = (n + 2) % 4 /\ m' = 2
\* One way gives `m` what can't be compared with its value, and then can't be taken.
Odd == (m' = "a" /\ n = 7 /\ n' = 0) \/ (n = 1 /\ n' = 3 /\ m' = 2)
Adds == Init /\ [][Jump \/ \E k \in 1..2 : Add(k)]_vars
Ups == Init /\ [][A!Up \/ B!Up]_vars
One == Adds /\ WF_vars(Add(1))
Two == Adds /\ WF_vars(Add(2))
Same == Adds /\ WF_vars(Jump)
Both == Adds /\ WF_vars(Jump) /\ WF_vars(Add(2))
Each == Adds /\ \A k \in 1..2 : WF_vars(Add(k))
UpOne == Ups /\ WF_vars(A!Up)
UpTwo == Ups /\ WF_vars(B!Up)
\* With a condition on the state, which may not hold again for good, or can't be worked out.
Weak == Adds /\ WF_vars(n = 1 /\ Add(2))
Strong == Adds /\ WF_vars(Add(1)) /\ SF_vars(n = 1 /\ Add(2))
Unlike == Adds /\ WF_vars(m = "a" /\ Add(2))
OddOne == Init /\ [][Odd \/ Add(1)]_vars /\ WF_vars(Odd)
Jumps == []<>(m = 2)
Returns == []<>(m = 1)
Small == m # 2
====

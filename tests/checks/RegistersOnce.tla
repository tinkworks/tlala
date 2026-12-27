---- MODULE RegistersOnce ----
\* What several ways of an action share is done once: a register that it reads or sets says how often.
EXTENDS Naturals, TLC
VARIABLES s, n
Init == s = {1} /\ n = 0 /\ TLCSet(1, 0)
\* The condition would hold for the first way, and then not for the second.
If == /\ n = 0
      /\ IF TLCGet(1) = 0
         THEN TLCSet(1, 1) /\ \E m \in s : n' = m
         ELSE n' = 5
      /\ UNCHANGED s
\* Two ways after one that counts, with more after them.
Or == /\ n = 0
      /\ TLCSet(1, TLCGet(1) + 1)
      /\ \/ n' = TLCGet(1)
         \/ \E m \in s : n' = m + 10 * TLCGet(1)
      /\ UNCHANGED s
\* The same at the end, where nothing follows.
EndIf == /\ n = 0
         /\ TLCSet(1, TLCGet(1) + 1)
         /\ IF s = {}
            THEN \E m \in s : n' = m /\ UNCHANGED s
            ELSE n' = TLCGet(1) /\ UNCHANGED s
EndOr == /\ n = 0
         /\ TLCSet(1, TLCGet(1) + 1)
         /\ (n' = TLCGet(1) /\ UNCHANGED s) \/ (n' = 10 * TLCGet(1) /\ UNCHANGED s)
One == n \in {0, 1}
Two == n \in {0, 1, 11}
Three == n \in {0, 1, 10}
====

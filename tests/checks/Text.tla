---- MODULE Text ----
\* A string that `Append`, `Head` and `Tail` change as they do a sequence.
EXTENDS Naturals, Sequences
VARIABLES s, n
Init == s = "" /\ n = 0
Add(c) == Len(s) < 3 /\ s' = Append(s, c) /\ UNCHANGED n
Turn == s # "" /\ n = 0 /\ s' = Append(Tail(s), Head(s)) /\ n' = 1
Next == Turn \/ (\E c \in {"a", "b"} : Add(c)) \/ UNCHANGED <<s, n>>
Short == s # "bab"
====

---- MODULE Grow ----
\* A union whose left side changes the variable, but by too much to say how, and whose right side changes it too.
EXTENDS Naturals
VARIABLES s, n
Big == 1..12
Init == s = {20} /\ n = 0
Next == /\ n < 3
        /\ n' = n + 1
        /\ s' = ((s \cup {5}) \ Big) \cup (s \ {20 + n})
Never == 5 \notin s
====

---- MODULE Met ----
\* Strings are met in the modules that are used before the ones that use them, after TLC's own names, and the
\* standard modules' names come before them.
EXTENDS Sequences, TLC, MetBelow
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Below == (CHOOSE s \in {"above", "below"} : TRUE) = "below"
Built == ToString({"other", "TRUE", "STRING"}) = ToString({"STRING", "TRUE", "other"})
         /\ (CHOOSE s \in {"other", "TRUE", "STRING"} : TRUE) = "STRING"
Standard == (CHOOSE s \in {"1", "n"} : TRUE) = "1" /\ (CHOOSE s \in {"late", "Nat"} : TRUE) = "Nat"
====

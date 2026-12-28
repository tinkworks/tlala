---- MODULE Doors ----
\* An action that does nothing for most elements of a variable, for a reason that is at another place for each of them:
\* more places than are remembered together. A door that was closed opens again, with all else as it was.
EXTENDS Integers, FiniteSets
CONSTANT Doors
VARIABLES waiting, open
vars == <<waiting, open>>

Init == waiting = Doors /\ open = [d \in Doors |-> FALSE]
Turn(d) == /\ open[d] \/ Cardinality({o \in Doors : open[o]}) < 2
           /\ open' = [open EXCEPT ![d] = ~@]
           /\ UNCHANGED waiting
Enter == /\ Cardinality(waiting) > Cardinality(Doors) - 2
         /\ \E d \in waiting : /\ open[d]
                               /\ waiting' = waiting \ {d}
         /\ UNCHANGED open
Next == (\E d \in Doors : Turn(d)) \/ Enter
Spec == Init /\ [][Next]_vars

Most == Cardinality(waiting) >= Cardinality(Doors) - 2
====

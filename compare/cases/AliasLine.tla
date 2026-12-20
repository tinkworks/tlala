---- MODULE AliasLine ----
\* waaagh's configs end with `ALIAS Alias`: it only changes how a counterexample prints. TLC 1.7.4
\* reads it as an invariant named ALIAS.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Alias == [y |-> x]
====

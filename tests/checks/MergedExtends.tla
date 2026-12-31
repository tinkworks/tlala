---- MODULE MergedExtends ----
\* A definition with the name of an unnamed instance's instance, in a module that is extended.
EXTENDS Naturals, MergedValue
VARIABLE x
L == INSTANCE MergedLocal
Init == x = 0
Next == x' = 1 - x
Hidden == x \in {0, 1} /\ <<L!Within, L!I!One>> = <<<<2, 11, 22>>, 11>>
Value == x \in {0, 1} /\ I = 5
====

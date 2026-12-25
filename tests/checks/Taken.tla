---- MODULE Taken ----
\* `<<a, b>> \in S` takes tuples of two, in an action as elsewhere: one of three is an error, and not its first two.
EXTENDS Integers
CONSTANT S
VARIABLE x

Two == {<<0, 1>>, <<1, 0>>}
Three == {<<0, 1>>, <<1, 0, 2>>}
Init == \E <<a, b>> \in Two : x = a
InitOf == \E <<a, b>> \in S : x = a
Next == \E <<a, b>> \in Two : x = a /\ x' = b
NextOf == \E <<a, b>> \in S : x = a /\ x' = b
Each == \A <<a, b>> \in S : a + b = 1
====

---- MODULE Offers ----
\* A fair action with a way that gives a variable something and then can't be taken: no step of it shows that, but asked of a step of
\* `Next` it compares what it gives with what is there, which may be an error.
EXTENDS Naturals, Sequences
CONSTANT How
VARIABLES n, x, f, s, q
vars == <<n, x, f, s, q>>
Init == n = 0 /\ x = 0 /\ f = [i \in 0..1 |-> 0] /\ s = {0} /\ q = <<0>>
Next ==
    \/ How = "stays" /\ n = 1 /\ n' = 2 /\ x' = "a" /\ UNCHANGED <<f, s, q>>
    \/ n < 2 /\ n' = n + 1 /\ x' = 1 /\ f' = [f EXCEPT ![1] = 1] /\ s' = s \cup {n + 1} /\ q' = Append(q, n)
Fits == x' = 1 /\ f' = [f EXCEPT ![1] = 1] /\ s' = s \cup {n + 1} /\ q' = Append(q, n)
Never ==
    /\ CASE How = "fits" -> Fits
         [] How = "whole" -> x' = "a" /\ UNCHANGED <<f, s, q>>
         [] How = "at" -> f' = [f EXCEPT ![0] = "a"] /\ UNCHANGED <<x, s, q>>
         [] How = "add" -> s' = s \cup {"a"} /\ UNCHANGED <<x, f, q>>
         [] How = "drop" -> s' = s \ {"a"} /\ UNCHANGED <<x, f, q>>
         [] How = "push" -> q' = Append(q, "a") /\ UNCHANGED <<x, f, s>>
    /\ n = 7
    /\ n' = 8
One == Never \/ (n = 1 /\ n' = 2 /\ Fits)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_vars(One)
\* `x` is compared only to say that it stays the same: neither the subscript nor a value that is given has it.
Same == n = 1 /\ n' = 2 /\ UNCHANGED <<f, s, q, x>>
Stays == Init /\ [][Next]_vars /\ WF_n(Same)
Moves == <>(n = 2)
====

---- MODULE Offers ----
\* A fair action with a way that gives a variable something and then can't be taken: no step of it shows that, but asked of a step of
\* `Next` it compares what it gives with what is there, which may be an error.
EXTENDS Naturals, Sequences
CONSTANT How
\* No state has anything in `e`.
VARIABLES n, x, f, s, q, e
vars == <<n, x, f, s, q, e>>
Init == n = 0 /\ x = 0 /\ f = [i \in 0..1 |-> 0] /\ s = {0} /\ q = <<0>> /\ e = {}
Next ==
    \/ How = "stays" /\ n = 1 /\ n' = 2 /\ x' = "a" /\ UNCHANGED <<f, s, q, e>>
    \/ n < 2 /\ n' = n + 1 /\ x' = 1 /\ f' = [f EXCEPT ![1] = 1] /\ s' = s \cup {n + 1} /\ q' = Append(q, n) /\ UNCHANGED e
Fits == x' = 1 /\ f' = [f EXCEPT ![1] = 1] /\ s' = s \cup {n + 1} /\ q' = Append(q, n) /\ UNCHANGED e
Never ==
    /\ CASE How = "fits" -> Fits
         [] How = "whole" -> x' = "a" /\ UNCHANGED <<f, s, q, e>>
         [] How = "at" -> f' = [f EXCEPT ![0] = "a"] /\ UNCHANGED <<x, s, q, e>>
         [] How = "add" -> s' = s \cup {"a"} /\ UNCHANGED <<x, f, q, e>>
         [] How = "drop" -> s' = s \ {"a"} /\ UNCHANGED <<x, f, q, e>>
         [] How = "push" -> q' = Append(q, "a") /\ UNCHANGED <<x, f, s, e>>
         [] How = "both" -> e' = (e \cup {1}) \ {"a"} /\ UNCHANGED <<x, f, s, q>>
         [] How = "two" -> e' = (e \cup {1}) \cup {"a"} /\ UNCHANGED <<x, f, s, q>>
    /\ n = 7
    /\ n' = 8
One == Never \/ (n = 1 /\ n' = 2 /\ Fits)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ WF_vars(One)
\* `x` is compared only to say that it stays the same: neither the subscript nor a value that is given has it.
Same == n = 1 /\ n' = 2 /\ UNCHANGED <<f, s, q, e, x>>
Stays == Init /\ [][Next]_vars /\ WF_n(Same)
Moves == <>(n = 2)
====

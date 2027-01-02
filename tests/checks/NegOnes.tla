---- MODULE NegOnes ----
(* Four variables that are all -1 at first (#315): a part of a state's key is then the number of -1, which
   has every bit set, as what stands for a state that isn't there. *)
EXTENDS Integers
CONSTANT N
VARIABLES a, b, c, d
vars == <<a, b, c, d>>
Init == a = -1 /\ b = -1 /\ c = -1 /\ d = -1
Next == /\ UNCHANGED <<c, d>>
        /\ \/ a < N /\ a' = a + 1 /\ b' = b
           \/ b < N /\ b' = b + 1 /\ a' = a
           \/ a' = -1 /\ b' = -1
Spec == Init /\ [][Next]_vars
\* Only from the first state, where a behavior may stay, is this wrong.
Leaves == <>(a # -1 \/ b # -1)
Sum == a + b
====

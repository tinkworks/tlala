---- MODULE Spin ----
\* Processes that are one loop for ever, so that there is no `pc`: Peterson's lock is below them
\* in Peterson.tla.
EXTENDS Naturals

(* --fair algorithm Spin
variables x = 0;
process P \in 1..3
begin
    a: while TRUE do
        with d \in {1, self} do
            x := (x + d) % 5;
        end with;
    end while;
end process;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "45590384" /\ chksum(tla) = "12e32e3b")
VARIABLE x

vars == << x >>

ProcSet == (1..3)

Init == (* Global variables *)
        /\ x = 0

P(self) == \E d \in {1, self}:
             x' = (x + d) % 5

Next == (\E self \in 1..3: P(self))

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Next)

\* END TRANSLATION 
\* A check reads this after the translation is in place.
Reaches == []<>(x = 0)
Bounded == x < 5
====

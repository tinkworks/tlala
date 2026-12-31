---- MODULE Peterson ----
EXTENDS Naturals

(* --algorithm Peterson {
  variables flag = [i \in {0, 1} |-> FALSE], turn \in {0, 1};
  fair process (p \in {0, 1})
  {
    ncs:- while (TRUE) {
            skip;
    a1:     flag[self] := TRUE;
    a2:     turn := 1 - self;
    a3:+    await \/ ~flag[1 - self]
                  \/ turn = self;
    cs:     skip;
    a4:     flag[self] := FALSE
          }
  }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "1497768e" /\ chksum(tla) = "b85b87c7")
VARIABLES flag, turn, pc

vars == << flag, turn, pc >>

ProcSet == ({0, 1})

Init == (* Global variables *)
        /\ flag = [i \in {0, 1} |-> FALSE]
        /\ turn \in {0, 1}
        /\ pc = [self \in ProcSet |-> "ncs"]

ncs(self) == /\ pc[self] = "ncs"
             /\ TRUE
             /\ pc' = [pc EXCEPT ![self] = "a1"]
             /\ UNCHANGED << flag, turn >>

a1(self) == /\ pc[self] = "a1"
            /\ flag' = [flag EXCEPT ![self] = TRUE]
            /\ pc' = [pc EXCEPT ![self] = "a2"]
            /\ turn' = turn

a2(self) == /\ pc[self] = "a2"
            /\ turn' = 1 - self
            /\ pc' = [pc EXCEPT ![self] = "a3"]
            /\ flag' = flag

a3(self) == /\ pc[self] = "a3"
            /\ \/ ~flag[1 - self]
               \/ turn = self
            /\ pc' = [pc EXCEPT ![self] = "cs"]
            /\ UNCHANGED << flag, turn >>

cs(self) == /\ pc[self] = "cs"
            /\ TRUE
            /\ pc' = [pc EXCEPT ![self] = "a4"]
            /\ UNCHANGED << flag, turn >>

a4(self) == /\ pc[self] = "a4"
            /\ flag' = [flag EXCEPT ![self] = FALSE]
            /\ pc' = [pc EXCEPT ![self] = "ncs"]
            /\ turn' = turn

p(self) == ncs(self) \/ a1(self) \/ a2(self) \/ a3(self) \/ cs(self)
              \/ a4(self)

Next == (\E self \in {0, 1}: p(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in {0, 1} : WF_vars((pc[self] # "ncs") /\ p(self)) /\ SF_vars(a3(self))

\* END TRANSLATION 

Excludes == ~(pc[0] = "cs" /\ pc[1] = "cs")
Alive == \A i \in {0, 1} : (pc[i] = "a1") ~> (pc[i] = "cs")
Both == <>(pc[0] = "cs")
====

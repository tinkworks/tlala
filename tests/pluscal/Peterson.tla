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

Excludes == ~(pc[0] = "cs" /\ pc[1] = "cs")
Alive == \A i \in {0, 1} : (pc[i] = "a1") ~> (pc[i] = "cs")
Both == <>(pc[0] = "cs")
====

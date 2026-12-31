---- MODULE Bare ----
\* An algorithm without a label: `pcal.trans` adds them, `Lbl_1` and on, first in the procedures.
EXTENDS Naturals, Sequences

(* --algorithm Bare
variables x = 0, y = 0, z \in 0..1;

procedure swap() begin
  x := y || y := x;
  z := 1 - z;
  z := 1 - z;
  return;
end procedure;

begin
  x := 1;
  y := 2;
  x := x + 1;
  while x < 6 do
    x := x + 1;
    if z = 1 then
      y := y + 1;
      x := x + y;
    else
      either y := 0; or skip; end either;
    end if;
    y := y + 2;
  end while;
  with d \in 0..1 do
    x := x - d;
  end with;
  call swap();
  x := x + 1;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "e760d9fe" /\ chksum(tla) = "542efe8c")
VARIABLES x, y, z, pc, stack

vars == << x, y, z, pc, stack >>

Init == (* Global variables *)
        /\ x = 0
        /\ y = 0
        /\ z \in 0..1
        /\ stack = << >>
        /\ pc = "Lbl_3"

Lbl_1 == /\ pc = "Lbl_1"
         /\ /\ x' = y
            /\ y' = x
         /\ z' = 1 - z
         /\ pc' = "Lbl_2"
         /\ stack' = stack

Lbl_2 == /\ pc = "Lbl_2"
         /\ z' = 1 - z
         /\ pc' = Head(stack).pc
         /\ stack' = Tail(stack)
         /\ UNCHANGED << x, y >>

swap == Lbl_1 \/ Lbl_2

Lbl_3 == /\ pc = "Lbl_3"
         /\ x' = 1
         /\ y' = 2
         /\ pc' = "Lbl_4"
         /\ UNCHANGED << z, stack >>

Lbl_4 == /\ pc = "Lbl_4"
         /\ x' = x + 1
         /\ pc' = "Lbl_5"
         /\ UNCHANGED << y, z, stack >>

Lbl_5 == /\ pc = "Lbl_5"
         /\ IF x < 6
               THEN /\ x' = x + 1
                    /\ IF z = 1
                          THEN /\ y' = y + 1
                               /\ pc' = "Lbl_6"
                          ELSE /\ \/ /\ y' = 0
                                  \/ /\ TRUE
                                     /\ y' = y
                               /\ pc' = "Lbl_7"
                    /\ stack' = stack
               ELSE /\ \E d \in 0..1:
                         x' = x - d
                    /\ stack' = << [ procedure |->  "swap",
                                     pc        |->  "Lbl_8" ] >>
                                 \o stack
                    /\ pc' = "Lbl_1"
                    /\ y' = y
         /\ z' = z

Lbl_7 == /\ pc = "Lbl_7"
         /\ y' = y + 2
         /\ pc' = "Lbl_5"
         /\ UNCHANGED << x, z, stack >>

Lbl_6 == /\ pc = "Lbl_6"
         /\ x' = x + y
         /\ pc' = "Lbl_7"
         /\ UNCHANGED << y, z, stack >>

Lbl_8 == /\ pc = "Lbl_8"
         /\ x' = x + 1
         /\ pc' = "Done"
         /\ UNCHANGED << y, z, stack >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == swap \/ Lbl_3 \/ Lbl_4 \/ Lbl_5 \/ Lbl_7 \/ Lbl_6 \/ Lbl_8
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 

Low == x <= 14
Lower == x < 9
====

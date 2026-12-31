---- MODULE Chosen ----
\* `PlusCal options`, which fairness and labels are asked for with, and a variable of a process whose set reads another one.
EXTENDS Naturals

(* PlusCal options (sf, label, labelRoot At, -lineWidth 100) *)

(* --algorithm Chosen
variables turn = 1, taken = 0;

process taker \in {1, 2}
  variables most \in 1..2, mine \in 0..most;
begin
  turn := 3 - turn;
  while mine < most do
    await turn = self;
    mine := mine + 1;
    taken := taken + 1;
    turn := 3 - self;
  end while;
end process;

process turner = 3
begin
Turn:
  while TRUE do
    turn := 3 - turn;
  end while;
end process;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "4e872b56" /\ chksum(tla) = "a72e7f5a")
VARIABLES turn, taken, pc, most, mine

vars == << turn, taken, pc, most, mine >>

ProcSet == ({1, 2}) \cup {3}

Init == (* Global variables *)
        /\ turn = 1
        /\ taken = 0
        (* Process taker *)
        /\ most \in [{1, 2} -> 1..2]
        /\ mine \in [{1, 2} -> 0..most[CHOOSE self \in  {1, 2} : TRUE]]
        /\ pc = [self \in ProcSet |-> CASE self \in {1, 2} -> "At1"
                                        [] self = 3 -> "Turn"]

At1(self) == /\ pc[self] = "At1"
             /\ turn' = 3 - turn
             /\ pc' = [pc EXCEPT ![self] = "At2"]
             /\ UNCHANGED << taken, most, mine >>

At2(self) == /\ pc[self] = "At2"
             /\ IF mine[self] < most[self]
                   THEN /\ turn = self
                        /\ mine' = [mine EXCEPT ![self] = mine[self] + 1]
                        /\ taken' = taken + 1
                        /\ turn' = 3 - self
                        /\ pc' = [pc EXCEPT ![self] = "At2"]
                   ELSE /\ pc' = [pc EXCEPT ![self] = "Done"]
                        /\ UNCHANGED << turn, taken, mine >>
             /\ most' = most

taker(self) == At1(self) \/ At2(self)

Turn == /\ pc[3] = "Turn"
        /\ turn' = 3 - turn
        /\ pc' = [pc EXCEPT ![3] = "Turn"]
        /\ UNCHANGED << taken, most, mine >>

turner == Turn

Next == turner
           \/ (\E self \in {1, 2}: taker(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in {1, 2} : SF_vars(taker(self))
        /\ SF_vars(turner)

\* END TRANSLATION 

Bounded == taken <= 4
Few == taken < 3
Ends == <>(pc[1] = "Done" /\ pc[2] = "Done")
====

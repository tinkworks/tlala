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

Bounded == taken <= 4
Few == taken < 3
Ends == <>(pc[1] = "Done" /\ pc[2] = "Done")
====

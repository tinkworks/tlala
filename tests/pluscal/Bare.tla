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

Low == x <= 14
Lower == x < 9
====

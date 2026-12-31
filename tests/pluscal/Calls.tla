---- MODULE Calls ----
\* Procedures of an algorithm without processes: one that calls itself, one that ends with a call, and variables that
\* two of them share the name of.
EXTENDS Naturals, Sequences

CONSTANTS Most, defaultInitValue

(* --algorithm Calls
variables n \in 0..Most, product = 1, depth = 0, seen = <<>>;

macro note(what) begin
  seen := Append(seen, what);
end macro;

procedure factorial(i = 0)
  variables left = i, unset;
begin
Enter:
  depth := depth + 1;
  if left > 1 then
Deeper:
    call factorial(left - 1);
Multiply:
    product := product * left;
    unset := product;
  end if;
Leave:
  depth := depth - 1;
  note(left);
  return;
end procedure;

procedure countdown(i = 0, step = 1)
begin
Down:
  if i >= step then
    call countdown(i - step, step);
    return;
  end if;
Last:
  call finish(i + 10);
  return;
end procedure;

procedure finish(value = 0)
  variable left = value + 1;
begin
Note:
  note(left);
Leave:
  return;
end procedure;

begin
Start:
  either
    call factorial(n);
  or
    call countdown(n, 2);
    goto Again;
  end either;
Between:
  skip;
Again:
  if Len(seen) < 4 then
    call finish(depth);
    goto Again;
  end if;
End:
  call finish(product);
end algorithm; *)

Fits == Len(stack) <= Most + 1
Empty == pc = "Done" => stack = <<>> /\ depth = 0
Shallow == Len(stack) < 3
NoTwenty == product < 6
====

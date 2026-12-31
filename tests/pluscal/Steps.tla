---- MODULE Steps ----
\* One body without processes, in the P syntax: each kind of statement, and junction lists
\* wherever an expression goes.
EXTENDS Naturals, Sequences, TLC

CONSTANT N

(* --fair algorithm Steps
variables x = 0, y \in 0..1, log = <<>>, r = [x |-> 0, y |-> <<0, 0>>];
          free;
define
    Small ==
        /\ x >= 0
        /\ \/ x <= N
           \/ x = N + 1
    Never == x # 3
end define;
macro bump(v, by) begin
    v := v + by;
end macro;
begin
Start:
    free := [a |-> 1, \* a comment with a semicolon; in it
             b |-> "a;b"];
Loop:
    while /\ x < N
          /\ \/ y = 0
             \/ y = 1
    do
        bump(x, 1 + y);
        log := Append(log, x);
        assert /\ x > 0
               /\ Len(log) > 0;
        print <<"x", x>>;
Mid:
        with i \in {j \in 1..2 : \E k \in 1..2 : j <= k}; j = i + x do
            await /\ j > 0
                  /\ \/ x > 0
                     \/ x = 0;
            r.x := j || r.y[1] := i || r.y[2] := r.y[1];
        end with;
        if x = 1 then
            skip;
        elsif x = 2 then
Inner:      y := 1 - y;
        else
            either
                y := 0;
            or
                when x > 2;
                goto Done;
            or
                skip;
            end either;
        end if;
After:
        r.y[(r.x % 2) + 1] := x;
    end while;
    x := CASE x > 2 -> 0 [] OTHER -> x;
    log := <<>>;
Last:
    if x = 0 then goto Done; end if;
Zero:
    x := 0;
end algorithm; *)
====

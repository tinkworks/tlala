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
\* BEGIN TRANSLATION (chksum(pcal) = "d8ca6cf4" /\ chksum(tla) = "346fd16a")
CONSTANT defaultInitValue
VARIABLES x, y, log, r, free, pc

(* define statement *)
Small ==
    /\ x >= 0
    /\ \/ x <= N
       \/ x = N + 1
Never == x # 3


vars == << x, y, log, r, free, pc >>

Init == (* Global variables *)
        /\ x = 0
        /\ y \in 0..1
        /\ log = <<>>
        /\ r = [x |-> 0, y |-> <<0, 0>>]
        /\ free = defaultInitValue
        /\ pc = "Start"

Start == /\ pc = "Start"
         /\ free' = [a |-> 1,
                     b |-> "a;b"]
         /\ pc' = "Loop"
         /\ UNCHANGED << x, y, log, r >>

Loop == /\ pc = "Loop"
        /\ IF /\ x < N
              /\ \/ y = 0
                 \/ y = 1
              THEN /\ x' = x + (1 + y)
                   /\ log' = Append(log, x')
                   /\ Assert(/\ x' > 0
                             /\ Len(log') > 0, 
                             "Failure of assertion at line 32, column 9.")
                   /\ PrintT(<<"x", x'>>)
                   /\ pc' = "Mid"
              ELSE /\ x' = (CASE x > 2 -> 0 [] OTHER -> x)
                   /\ log' = <<>>
                   /\ pc' = "Last"
        /\ UNCHANGED << y, r, free >>

Mid == /\ pc = "Mid"
       /\ \E i \in {j \in 1..2 : \E k \in 1..2 : j <= k}:
            LET j == i + x IN
              /\ /\ j > 0
                 /\ \/ x > 0
                    \/ x = 0
              /\ r' = [r EXCEPT !.x = j,
                                !.y[1] = i,
                                !.y[2] = r.y[1]]
       /\ IF x = 1
             THEN /\ TRUE
                  /\ pc' = "After"
                  /\ y' = y
             ELSE /\ IF x = 2
                        THEN /\ pc' = "Inner"
                             /\ y' = y
                        ELSE /\ \/ /\ y' = 0
                                   /\ pc' = "After"
                                \/ /\ x > 2
                                   /\ pc' = "Done"
                                   /\ y' = y
                                \/ /\ TRUE
                                   /\ pc' = "After"
                                   /\ y' = y
       /\ UNCHANGED << x, log, free >>

Inner == /\ pc = "Inner"
         /\ y' = 1 - y
         /\ pc' = "After"
         /\ UNCHANGED << x, log, r, free >>

After == /\ pc = "After"
         /\ r' = [r EXCEPT !.y[(r.x % 2) + 1] = x]
         /\ pc' = "Loop"
         /\ UNCHANGED << x, y, log, free >>

Last == /\ pc = "Last"
        /\ IF x = 0
              THEN /\ pc' = "Done"
              ELSE /\ pc' = "Zero"
        /\ UNCHANGED << x, y, log, r, free >>

Zero == /\ pc = "Zero"
        /\ x' = 0
        /\ pc' = "Done"
        /\ UNCHANGED << y, log, r, free >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == Start \/ Loop \/ Mid \/ Inner \/ After \/ Last \/ Zero
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Next)

Termination == <>(pc = "Done")

\* END TRANSLATION 
====

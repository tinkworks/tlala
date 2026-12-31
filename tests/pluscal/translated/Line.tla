---- MODULE Line ----
\* Single processes with `=`, one that loops for ever beside one that ends, a deadlock and a failing `assert`.
EXTENDS Naturals, Sequences, TLC

CONSTANTS Jobs, Cap

(* --algorithm Line
variables queue = <<>>, done = {};
define
    Cardinality == Len(queue)
end define;
macro put(q, job) begin
    await Len(q) < Cap;
    q := Append(q, job);
end macro;
fair process Maker = "maker"
variables todo = Jobs;
begin
    make:
    while todo # {} do
        with j \in todo do
            put(queue, j);
            todo := todo \ {j};
        end with;
    end while;
end process;
fair process Taker = "taker"
variable cur = 0;
begin
    take:
    while TRUE do
        await queue # <<>>;
        cur := Head(queue);
        queue := Tail(queue);
    note:
        done := done \cup {cur};
    check:
        assert /\ cur \in done
               /\ Cap > 1 \/ Cardinality < Cap;
    end while;
end process;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "a7e87426" /\ chksum(tla) = "a263c725")
VARIABLES queue, done, pc

(* define statement *)
Cardinality == Len(queue)

VARIABLES todo, cur

vars == << queue, done, pc, todo, cur >>

ProcSet == {"maker"} \cup {"taker"}

Init == (* Global variables *)
        /\ queue = <<>>
        /\ done = {}
        (* Process Maker *)
        /\ todo = Jobs
        (* Process Taker *)
        /\ cur = 0
        /\ pc = [self \in ProcSet |-> CASE self = "maker" -> "make"
                                        [] self = "taker" -> "take"]

make == /\ pc["maker"] = "make"
        /\ IF todo # {}
              THEN /\ \E j \in todo:
                        /\ Len(queue) < Cap
                        /\ queue' = Append(queue, j)
                        /\ todo' = todo \ {j}
                   /\ pc' = [pc EXCEPT !["maker"] = "make"]
              ELSE /\ pc' = [pc EXCEPT !["maker"] = "Done"]
                   /\ UNCHANGED << queue, todo >>
        /\ UNCHANGED << done, cur >>

Maker == make

take == /\ pc["taker"] = "take"
        /\ queue # <<>>
        /\ cur' = Head(queue)
        /\ queue' = Tail(queue)
        /\ pc' = [pc EXCEPT !["taker"] = "note"]
        /\ UNCHANGED << done, todo >>

note == /\ pc["taker"] = "note"
        /\ done' = (done \cup {cur})
        /\ pc' = [pc EXCEPT !["taker"] = "check"]
        /\ UNCHANGED << queue, todo, cur >>

check == /\ pc["taker"] = "check"
         /\ Assert(/\ cur \in done
                   /\ Cap > 1 \/ Cardinality < Cap, 
                   "Failure of assertion at line 38, column 9.")
         /\ pc' = [pc EXCEPT !["taker"] = "take"]
         /\ UNCHANGED << queue, done, todo, cur >>

Taker == take \/ note \/ check

Next == Maker \/ Taker

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Maker)
        /\ WF_vars(Taker)

\* END TRANSLATION 

Finishes == <>(done = Jobs)
Short == Len(queue) < Cap
====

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

Finishes == <>(done = Jobs)
Short == Len(queue) < Cap
====

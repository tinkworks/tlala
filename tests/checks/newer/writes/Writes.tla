---- MODULE Writes ----
\* What is written, how often and in which order. The files that a check leaves are in expected.tsv.
EXTENDS Integers, Sequences, TLC, CSV, IOUtils, Json, CBOR
VARIABLE x

Text(open) == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> open]
Log(what) == CSVWrite("%s", <<what>>, "order.csv")

Next == \/ x < 4 /\ x' = x + 2 /\ Log(<<"up", x>>)
        \/ x > 1 /\ Log(<<"down", x>>) /\ x' = x - 1

\* A constant is worked out once, before the first state, and not again.
Once == CSVWrite("once", <<>>, "once.csv")
OnceText == Serialize("text\n", "text.txt", Text(<<"CREATE", "APPEND">>)).exitValue = 0
Init == x \in {0, 1} /\ CSVWrite("init %s", <<x>>, "init.csv") /\ Once /\ OnceText
Inv == Once /\ OnceText /\ Log(<<"inv", x>>)
Spec == Init /\ [][Next]_x
\* A program isn't run before there is a state.
Run == IOExec(<<"sh", "-c", "echo run >> run.txt">>).exitValue = 0
\* What is written is read again as it is by then.
Last == JsonSerialize("deep/er/last.json", [x |-> x]) /\ JsonDeserialize("deep/er/last.json").x = x
        /\ CBORSerialize("last.cbor", <<x>>) /\ CBORDeserialize("last.cbor")[1] = x
Record == CSVWriteRecord([x |-> x, twice |-> 2 * x], ",", CSVRecords("record.csv") = 0, "record.csv")
\* There is a file before the first state, and what is read of it in a constant stays.
Before == ndJsonSerialize("before.ndjson", <<1, 2>>)
Lines == ndJsonDeserialize("before.ndjson")
Kept == ndJsonSerialize("before.ndjson", <<x>>) /\ Lines = <<1, 2>>
ASSUME Before

Small == x < 4 /\ Log(<<"small", x>>)
Goes == Log(<<"goes", x, x'>>)
Seen == IF Log(<<"view", x>>) THEN x \div 2 ELSE 0
Post == CSVWrite("%s", <<TLCGet("stats").distinct>>, "post.csv")
Low == []<>(x < 9)
====

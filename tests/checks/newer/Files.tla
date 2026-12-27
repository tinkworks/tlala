---- MODULE Files ----
\* Files of JSON, read from the folder that the check runs in.
EXTENDS Integers, Sequences, Json, TLC
VARIABLE x
Log == ndJsonDeserialize("Files.log.ndjson")
All == JsonDeserialize("Files.json")
None == JsonDeserialize("no-such-file.json")
ASSUME Len(Log) = 4 /\ Log[1] = [to |-> 2, by |-> "a"] /\ Log[3].by = "\"b\"\\\n" /\ Log[4] = <<>>
ASSUME All.empty = <<>> /\ All.none = <<>> /\ DOMAIN All.nested = {"0", "1"} /\ All.nested["1"] = <<TRUE, FALSE, <<-1>>>>
       /\ All.twice = 2 /\ All.name = "Aé" /\ {All.name} = {"Aé"}
Init == x = 0
Next == x + 1 \in DOMAIN Log /\ "to" \in DOMAIN Log[x + 1] /\ x' = Log[x + 1].to - 1
Below == x < 2
Named == x < 2 \/ JsonDeserialize("Files." \o Log[x].by) = 1
Missing == x < 1 \/ None = 1
Null == x < 1 \/ JsonDeserialize("Files.null.json") = 1
Lines == x < 1 \/ JsonDeserialize("Files.log.ndjson") = 1
Number == x < 1 \/ JsonDeserialize(x) = 1
====

---- MODULE Taking ----
\* Actions that go through the elements of a variable, one by one or those that pass a test, after other tests and
\* before other parts, and actions whose ways part in the middle.
EXTENDS Integers, FiniteSets
CONSTANT Procs
VARIABLES sent, got, at, turn
vars == <<sent, got, at, turn>>

Init == sent = {} /\ got = [p \in Procs |-> {}] /\ at = [p \in Procs |-> 0] /\ turn = 0

Send(p) == /\ at[p] < 2
           /\ IF Cardinality(got[p]) < 2
              THEN /\ \/ sent' = sent \cup {[from |-> p, n |-> at[p]]}
                      \/ sent' = sent \cup {[from |-> p, n |-> 2]}
                   /\ at' = [at EXCEPT ![p] = @ + 1]
              ELSE /\ at' = [at EXCEPT ![p] = 2]
                   /\ sent' = sent
           /\ UNCHANGED <<got, turn>>

Take(p) == /\ at[p] > 0
           /\ \E m \in sent : /\ m.from # p
                              /\ m \notin got[p]
                              /\ got' = [got EXCEPT ![p] = @ \cup {m}]
           /\ turn' = IF Cardinality(got'[p]) > 1 THEN 1 - turn ELSE turn
           /\ UNCHANGED <<sent, at>>

Lose(p) == \E m \in {o \in sent : o.from = p} :
              /\ m.n < at[p]
              /\ sent' = sent \ {m}
              /\ \/ turn' = turn
                 \/ turn = 0 /\ turn' = 1
              /\ UNCHANGED <<got, at>>

\* Reads all of the variable that it goes through.
Clear == /\ turn = 1
         /\ \E m \in sent : /\ \A o \in sent : o.n <= m.n
                            /\ sent' = {m}
         /\ turn' = 0
         /\ UNCHANGED <<got, at>>

Next == \/ \E p \in Procs : Send(p) \/ Take(p) \/ Lose(p)
        \/ Clear
Spec == Init /\ [][Next]_vars

Few == \A p \in Procs : Cardinality(got[p]) < 3
Kept == \A p \in Procs : got[p] \subseteq sent

\* What is tested first fails, also when there is nothing to go through.
FirstFails == Next \/ (at[0] > 0 /\ \E m \in sent : m.n > 5 /\ UNCHANGED vars)
\* The test fails for an element of one process: all of the filter is worked out first.
TestFails == Next \/ \E m \in {o \in sent : IF o.n = 2 THEN o.none ELSE TRUE} : m.n > 5 /\ UNCHANGED vars
\* What is tested first fails only later, when it went well before, and with nothing to go through too.
LaterFails == Next \/ (/\ (turn = 1 /\ at[1] = 2 => at[0] > 0)
                       /\ \E m \in sent : m.n > 5 /\ UNCHANGED vars)
\* What is tested first fails, and with no processes there is nothing after it: in the middle, and at the end.
Nobody == /\ at[0] > 0
          /\ \E p \in Procs : \E m \in sent : got' = [got EXCEPT ![p] = {m}]
          /\ UNCHANGED <<sent, at, turn>>
NobodyLast == at[0] > 0 /\ \E p \in Procs : \E m \in sent : m.n > p /\ UNCHANGED vars
\* The variable isn't a set in the first state, where what is tested first says so.
InitNone == sent = "none" /\ got = [p \in Procs |-> {}] /\ at = [p \in Procs |-> 0] /\ turn = 0
NextNone == \/ /\ turn = 0 /\ turn' = 1
               /\ sent' = {[from |-> 1, n |-> 0], [from |-> 1, n |-> 1]}
               /\ UNCHANGED <<got, at>>
            \/ /\ at[1] + turn > 0 /\ at[1] < 3
               /\ \E m \in sent : at' = [at EXCEPT ![1] = @ + m.n + 1]
               /\ UNCHANGED <<sent, got, turn>>
====

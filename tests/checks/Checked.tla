---- MODULE Checked ----
\* Choices that only checks of the next state follow, with tests before them or none.
EXTENDS Integers
CONSTANTS Procs, Most
VARIABLES at, wait, sent, turn
vars == <<at, wait, sent, turn>>

Init == at = [p \in Procs |-> 0] /\ wait = [p \in Procs |-> 0] /\ sent = {} /\ turn = 0

Tick == wait' = [p \in Procs |-> wait[p] + 1] /\ turn' = 1 - turn /\ UNCHANGED <<at, sent>>
Send(p) == /\ at[p] = 0 /\ at' = [at EXCEPT ![p] = 1]
           /\ wait' = [wait EXCEPT ![p] = 0] /\ sent' = sent \cup {p} /\ UNCHANGED turn
Take(p) == \E some \in SUBSET sent : /\ at[p] = 1 /\ p \in some
                                     /\ sent' = sent \ some
                                     /\ at' = [at EXCEPT ![p] = IF some = {p} THEN 0 ELSE 2]
                                     /\ wait' = [wait EXCEPT ![p] = 0]
                                     /\ UNCHANGED turn
Rest(p) == at[p] = 2 /\ turn = 1 /\ at' = [at EXCEPT ![p] = 0] /\ UNCHANGED <<wait, sent, turn>>
Way == Tick \/ \E p \in Procs : Send(p) \/ Take(p) \/ Rest(p)

Soon == \A p \in Procs : wait'[p] <= Most
Unless == \A p \in Procs : at'[p] = 1 => p \in sent' \/ turn' = 0

Next == Way /\ Soon /\ Unless
Spec == Init /\ [][Next]_vars

\* The same with a test before the choice.
Before == ~(\A p \in Procs : wait[p] = Most) /\ Way /\ Soon
\* The same with a definition before it, and with a check of the current state after it.
Defined == LET low == \E p \in Procs : wait[p] < Most IN (Tick \/ \E p \in Procs : (low /\ Send(p)) \/ Take(p) \/ Rest(p)) /\ Soon
Now == Way /\ Soon /\ ~(\A p \in Procs : wait[p] = Most)
\* The check fails, for the steps of one way only.
CheckFails == Way /\ Soon /\ ((\E p \in Procs : at'[p] = 2) => at'[0] = 0)
\* With no way at all, the check, which would fail, isn't asked.
Nobody == (\E p \in Procs : Send(p)) /\ at'[0] = 0

\* Many ways.
Many == /\ \E i \in 1..10, j \in 1..10 : /\ turn + at[1] + wait[2] + i + j = 12 /\ sent = {}
                                         /\ turn' = (turn + i) % 10 /\ at' = [at EXCEPT ![1] = (@ + j) % 10]
                                         /\ wait' = [wait EXCEPT ![2] = (@ + i * 3) % 10] /\ UNCHANGED sent
        /\ turn' + at'[1] < 17

Alone == \A p \in Procs : at[p] # 2
Low == \A p \in Procs : wait[p] <= Most
====

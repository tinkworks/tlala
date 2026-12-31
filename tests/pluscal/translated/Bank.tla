---- MODULE Bank ----
\* The C syntax: two sets of processes and one process alone, locals, macros with a lock, blocks.
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Readers, Writers

(* --algorithm Bank {
  variables lock = 0, balance = 2, seen = [r \in Readers |-> 0];
  define {
    NotBelow == balance >= 0
    Alone == \A i, j \in Writers : (pc[i] = "take" /\ pc[j] = "take") => i = j
    Locked == lock = 0
  }
  macro acquire(who) { await lock = 0; lock := who }
  macro release() { lock := 0 }
  macro move(table, key, value) { table[key] := value }

  fair process (w \in Writers)
    variables amount \in {1, 2}, tries = 0, hist = [i \in 1..2 |-> 0];
  {
    enter: acquire(self);
    take:  if (balance >= amount) {
             balance := balance - amount;
             tries := tries + 1;
             hist[tries] := balance
           }; else
             tries := tries + 1;
    free:  release();
    again: if (tries < 2) goto enter;
  }

  fair+ process (r \in Readers)
    variable last = self;
  {
    read: while (last # 0) {
            with (v = balance, k \in {0, 1}) {
              move(seen, self, v + k);
              last := k
            }
          }
  }

  process (audit = 0)
    variables count = 0;
  {
    look:+ either { await balance = 0; count := 1 };
           or { await balance > 0; count := 2 }
           or skip;
    peek:  if (count = 1) count := 0; else count := 3;
    show:- print count
  }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "32f4a2f6" /\ chksum(tla) = "203bfce3")
VARIABLES lock, balance, seen, pc

(* define statement *)
NotBelow == balance >= 0
Alone == \A i, j \in Writers : (pc[i] = "take" /\ pc[j] = "take") => i = j
Locked == lock = 0

VARIABLES amount, tries, hist, last, count

vars == << lock, balance, seen, pc, amount, tries, hist, last, count >>

ProcSet == (Writers) \cup (Readers) \cup {0}

Init == (* Global variables *)
        /\ lock = 0
        /\ balance = 2
        /\ seen = [r \in Readers |-> 0]
        (* Process w *)
        /\ amount \in [Writers -> {1, 2}]
        /\ tries = [self \in Writers |-> 0]
        /\ hist = [self \in Writers |-> [i \in 1..2 |-> 0]]
        (* Process r *)
        /\ last = [self \in Readers |-> self]
        (* Process audit *)
        /\ count = 0
        /\ pc = [self \in ProcSet |-> CASE self \in Writers -> "enter"
                                        [] self \in Readers -> "read"
                                        [] self = 0 -> "look"]

enter(self) == /\ pc[self] = "enter"
               /\ lock = 0
               /\ lock' = self
               /\ pc' = [pc EXCEPT ![self] = "take"]
               /\ UNCHANGED << balance, seen, amount, tries, hist, last, count >>

take(self) == /\ pc[self] = "take"
              /\ IF balance >= amount[self]
                    THEN /\ balance' = balance - amount[self]
                         /\ tries' = [tries EXCEPT ![self] = tries[self] + 1]
                         /\ hist' = [hist EXCEPT ![self][tries'[self]] = balance']
                    ELSE /\ tries' = [tries EXCEPT ![self] = tries[self] + 1]
                         /\ UNCHANGED << balance, hist >>
              /\ pc' = [pc EXCEPT ![self] = "free"]
              /\ UNCHANGED << lock, seen, amount, last, count >>

free(self) == /\ pc[self] = "free"
              /\ lock' = 0
              /\ pc' = [pc EXCEPT ![self] = "again"]
              /\ UNCHANGED << balance, seen, amount, tries, hist, last, count >>

again(self) == /\ pc[self] = "again"
               /\ IF tries[self] < 2
                     THEN /\ pc' = [pc EXCEPT ![self] = "enter"]
                     ELSE /\ pc' = [pc EXCEPT ![self] = "Done"]
               /\ UNCHANGED << lock, balance, seen, amount, tries, hist, last, 
                               count >>

w(self) == enter(self) \/ take(self) \/ free(self) \/ again(self)

read(self) == /\ pc[self] = "read"
              /\ IF last[self] # 0
                    THEN /\ LET v == balance IN
                              \E k \in {0, 1}:
                                /\ seen' = [seen EXCEPT ![self] = v + k]
                                /\ last' = [last EXCEPT ![self] = k]
                         /\ pc' = [pc EXCEPT ![self] = "read"]
                    ELSE /\ pc' = [pc EXCEPT ![self] = "Done"]
                         /\ UNCHANGED << seen, last >>
              /\ UNCHANGED << lock, balance, amount, tries, hist, count >>

r(self) == read(self)

look == /\ pc[0] = "look"
        /\ \/ /\ balance = 0
              /\ count' = 1
           \/ /\ balance > 0
              /\ count' = 2
           \/ /\ TRUE
              /\ count' = count
        /\ pc' = [pc EXCEPT ![0] = "peek"]
        /\ UNCHANGED << lock, balance, seen, amount, tries, hist, last >>

peek == /\ pc[0] = "peek"
        /\ IF count = 1
              THEN /\ count' = 0
              ELSE /\ count' = 3
        /\ pc' = [pc EXCEPT ![0] = "show"]
        /\ UNCHANGED << lock, balance, seen, amount, tries, hist, last >>

show == /\ pc[0] = "show"
        /\ PrintT(count)
        /\ pc' = [pc EXCEPT ![0] = "Done"]
        /\ UNCHANGED << lock, balance, seen, amount, tries, hist, last, count >>

audit == look \/ peek \/ show

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == audit
           \/ (\E self \in Writers: w(self))
           \/ (\E self \in Readers: r(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Writers : WF_vars(w(self))
        /\ \A self \in Readers : SF_vars(r(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 
====

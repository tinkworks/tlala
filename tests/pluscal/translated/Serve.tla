---- MODULE Serve ----
\* Procedures of processes, in the C syntax: a stack for each process, fairness for what a process calls, labels with `+` and
\* `-` in a procedure, and names that are there twice, which `pcal.trans` changes.
EXTENDS Naturals, Sequences, FiniteSets, TLC

(* --algorithm Serve {
  variables lock = 0, done = {}, log = 0;

  define { Free == lock = 0 }

  procedure acquire(who = 0) {
    Wait:+
      await Free;
      lock := who;
    Got:
      return;
  }

  procedure release()
    variable who = lock; {
    Drop:
      assert who = self;
      lock := 0;
    Rest:-
      log := (log + who) % 3;
      return;
  }

  procedure work(twice = FALSE)
    variables round = IF twice THEN 2 ELSE 1; {
    Loop:
      while (round > 0) {
        call acquire(self);
      Inside:
        round := round - 1;
        call release();
      };
      return;
  }

  fair process (client \in {1, 2})
    variables round = 0; {
    Loop:
      with (again \in {TRUE, self = 1}) { call work(again) };
    Finish:
      done := done \cup {self};
      round := round + 1;
  }

  fair process (boss = 3)
    variables round \in {1}; {
    Start:
      call acquire(3);
    Inside:
      call release();
      goto Finish;
    Finish:
      await Cardinality(done) = 2;
      done := done \cup {3};
  }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "2c737eca" /\ chksum(tla) = "89d5fe16")
\* Label Loop of procedure work at line 32 col 7 changed to Loop_
\* Label Inside of procedure work at line 35 col 9 changed to Inside_
\* Label Finish of process client at line 46 col 7 changed to Finish_
\* Process variable round of process client at line 42 col 15 changed to round_
\* Process variable round of process boss at line 51 col 15 changed to round_b
\* Procedure variable who of procedure release at line 20 col 14 changed to who_
VARIABLES lock, done, log, pc, stack

(* define statement *)
Free == lock = 0

VARIABLES who, who_, twice, round, round_, round_b

vars == << lock, done, log, pc, stack, who, who_, twice, round, round_, 
           round_b >>

ProcSet == ({1, 2}) \cup {3}

Init == (* Global variables *)
        /\ lock = 0
        /\ done = {}
        /\ log = 0
        (* Procedure acquire *)
        /\ who = [ self \in ProcSet |-> 0]
        (* Procedure release *)
        /\ who_ = [ self \in ProcSet |-> lock]
        (* Procedure work *)
        /\ twice = [ self \in ProcSet |-> FALSE]
        /\ round = [ self \in ProcSet |-> IF twice[self] THEN 2 ELSE 1]
        (* Process client *)
        /\ round_ = [self \in {1, 2} |-> 0]
        (* Process boss *)
        /\ round_b \in {1}
        /\ stack = [self \in ProcSet |-> << >>]
        /\ pc = [self \in ProcSet |-> CASE self \in {1, 2} -> "Loop"
                                        [] self = 3 -> "Start"]

Wait(self) == /\ pc[self] = "Wait"
              /\ Free
              /\ lock' = who[self]
              /\ pc' = [pc EXCEPT ![self] = "Got"]
              /\ UNCHANGED << done, log, stack, who, who_, twice, round, 
                              round_, round_b >>

Got(self) == /\ pc[self] = "Got"
             /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
             /\ who' = [who EXCEPT ![self] = Head(stack[self]).who]
             /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
             /\ UNCHANGED << lock, done, log, who_, twice, round, round_, 
                             round_b >>

acquire(self) == Wait(self) \/ Got(self)

Drop(self) == /\ pc[self] = "Drop"
              /\ Assert(who_[self] = self, 
                        "Failure of assertion at line 22, column 7.")
              /\ lock' = 0
              /\ pc' = [pc EXCEPT ![self] = "Rest"]
              /\ UNCHANGED << done, log, stack, who, who_, twice, round, 
                              round_, round_b >>

Rest(self) == /\ pc[self] = "Rest"
              /\ log' = (log + who_[self]) % 3
              /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
              /\ who_' = [who_ EXCEPT ![self] = Head(stack[self]).who_]
              /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
              /\ UNCHANGED << lock, done, who, twice, round, round_, round_b >>

release(self) == Drop(self) \/ Rest(self)

Loop_(self) == /\ pc[self] = "Loop_"
               /\ IF round[self] > 0
                     THEN /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "acquire",
                                                                      pc        |->  "Inside_",
                                                                      who       |->  who[self] ] >>
                                                                  \o stack[self]]
                             /\ who' = [who EXCEPT ![self] = self]
                          /\ pc' = [pc EXCEPT ![self] = "Wait"]
                          /\ UNCHANGED << twice, round >>
                     ELSE /\ pc' = [pc EXCEPT ![self] = Head(stack[self]).pc]
                          /\ round' = [round EXCEPT ![self] = Head(stack[self]).round]
                          /\ twice' = [twice EXCEPT ![self] = Head(stack[self]).twice]
                          /\ stack' = [stack EXCEPT ![self] = Tail(stack[self])]
                          /\ who' = who
               /\ UNCHANGED << lock, done, log, who_, round_, round_b >>

Inside_(self) == /\ pc[self] = "Inside_"
                 /\ round' = [round EXCEPT ![self] = round[self] - 1]
                 /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "release",
                                                          pc        |->  "Loop_",
                                                          who_      |->  who_[self] ] >>
                                                      \o stack[self]]
                 /\ who_' = [who_ EXCEPT ![self] = lock]
                 /\ pc' = [pc EXCEPT ![self] = "Drop"]
                 /\ UNCHANGED << lock, done, log, who, twice, round_, round_b >>

work(self) == Loop_(self) \/ Inside_(self)

Loop(self) == /\ pc[self] = "Loop"
              /\ \E again \in {TRUE, self = 1}:
                   /\ /\ stack' = [stack EXCEPT ![self] = << [ procedure |->  "work",
                                                               pc        |->  "Finish_",
                                                               round     |->  round[self],
                                                               twice     |->  twice[self] ] >>
                                                           \o stack[self]]
                      /\ twice' = [twice EXCEPT ![self] = again]
                   /\ round' = [round EXCEPT ![self] = IF twice'[self] THEN 2 ELSE 1]
                   /\ pc' = [pc EXCEPT ![self] = "Loop_"]
              /\ UNCHANGED << lock, done, log, who, who_, round_, round_b >>

Finish_(self) == /\ pc[self] = "Finish_"
                 /\ done' = (done \cup {self})
                 /\ round_' = [round_ EXCEPT ![self] = round_[self] + 1]
                 /\ pc' = [pc EXCEPT ![self] = "Done"]
                 /\ UNCHANGED << lock, log, stack, who, who_, twice, round, 
                                 round_b >>

client(self) == Loop(self) \/ Finish_(self)

Start == /\ pc[3] = "Start"
         /\ /\ stack' = [stack EXCEPT ![3] = << [ procedure |->  "acquire",
                                                  pc        |->  "Inside",
                                                  who       |->  who[3] ] >>
                                              \o stack[3]]
            /\ who' = [who EXCEPT ![3] = 3]
         /\ pc' = [pc EXCEPT ![3] = "Wait"]
         /\ UNCHANGED << lock, done, log, who_, twice, round, round_, round_b >>

Inside == /\ pc[3] = "Inside"
          /\ stack' = [stack EXCEPT ![3] = << [ procedure |->  "release",
                                                pc        |->  "Finish",
                                                who_      |->  who_[3] ] >>
                                            \o stack[3]]
          /\ who_' = [who_ EXCEPT ![3] = lock]
          /\ pc' = [pc EXCEPT ![3] = "Drop"]
          /\ UNCHANGED << lock, done, log, who, twice, round, round_, round_b >>

Finish == /\ pc[3] = "Finish"
          /\ Cardinality(done) = 2
          /\ done' = (done \cup {3})
          /\ pc' = [pc EXCEPT ![3] = "Done"]
          /\ UNCHANGED << lock, log, stack, who, who_, twice, round, round_, 
                          round_b >>

boss == Start \/ Inside \/ Finish

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == boss
           \/ (\E self \in ProcSet:  \/ acquire(self) \/ release(self)
                                     \/ work(self))
           \/ (\E self \in {1, 2}: client(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in {1, 2} : /\ WF_vars(client(self))
                                /\ WF_vars(work(self))
                                /\ WF_vars(acquire(self))
                                /\ SF_vars(Wait(self))                                /\ WF_vars((pc[self] # "Rest") /\ release(self))
        /\ /\ WF_vars(boss)
           /\ WF_vars(acquire(3)) /\ SF_vars(Wait(3))
           /\ WF_vars((pc[3] # "Rest") /\ release(3))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 

Alone == \A i, j \in 1..3 : pc[i] = "Inside" /\ pc[j] = "Inside" => i = j
AllDone == <>(done = 1..3)
Taken == pc[3] = "Wait" ~> pc[3] = "Got"
Never == done # {1, 2}
====

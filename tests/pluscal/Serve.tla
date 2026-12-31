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

Alone == \A i, j \in 1..3 : pc[i] = "Inside" /\ pc[j] = "Inside" => i = j
AllDone == <>(done = 1..3)
Taken == pc[3] = "Wait" ~> pc[3] = "Got"
Never == done # {1, 2}
====

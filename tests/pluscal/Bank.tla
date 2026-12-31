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
====

---- MODULE RegistersLet ----
\* How often a value that a LET defines is worked out, which shows where it reads a register: each time that it is used
\* around an action, in a part of an Init, in an ENABLED and in a prime, and once where the LET is part of another value.
\* No state is wrong: TLC takes the steps of a counterexample again, with what the registers hold by then.
EXTENDS Naturals, TLC
VARIABLES s, n
Init == s = {1} /\ n = 0 /\ TLCSet(1, 0)
Same == UNCHANGED <<s, n>>
\* Both ways of the \/ read it, the second after a step that sets it: 1 and 2.
Ways == LET c == TLCGet(1)
        IN /\ n = 0
           /\ \/ \E m \in s : n' = m + c
              \/ n' = 1 + c
           /\ TLCSet(1, c + 1)
           /\ UNCHANGED s
\* The same for an argument, which is kept: 1 twice.
Passed(c) == /\ n = 0
             /\ \/ \E m \in s : n' = m + c
                \/ n' = 1 + c
             /\ TLCSet(1, c + 1)
             /\ UNCHANGED s
Argument == Passed(TLCGet(1))
\* One after the other in one step.
Next == n = 0 /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ n' = c /\ UNCHANGED s
\* A condition is a value once each variable has its next one, and before that a part of the action.
After == n = 0 /\ n' = 1 /\ UNCHANGED s /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0
Before == n = 0 /\ (LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0) /\ n' = 1 /\ UNCHANGED s
Later == n = 0 /\ ((n' = 1 /\ UNCHANGED s) \/ FALSE) /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0
All == n = 0 /\ (\A i \in {1} : LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0) /\ n' = 1 /\ UNCHANGED s
Implied == n = 0 /\ (TRUE => LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0) /\ n' = 1 /\ UNCHANGED s
Value == n = 0 /\ n' = (LET c == TLCGet(1) IN IF c = 0 /\ TLCSet(1, 7) THEN c ELSE 9) /\ UNCHANGED s
\* In an ENABLED an argument isn't kept either.
Kept(c) == c = 0 /\ TLCSet(1, 7) /\ c = 0
Enabled == n = 0 /\ (ENABLED (n' = 1 /\ Kept(TLCGet(1)))) /\ n' = 1 /\ UNCHANGED s
Around(c) == LET d == c + 0 IN ENABLED (n' = 1 /\ d = 0 /\ TLCSet(1, 7) /\ d = 0)
Given == n = 0 /\ Around(TLCGet(1)) /\ n' = 1 /\ UNCHANGED s
Defined == n = 0 /\ (ENABLED (n' = 1 /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0)) /\ n' = 1 /\ UNCHANGED s
\* Nor in what is primed.
Primed == n = 0 /\ n' = 1 /\ UNCHANGED s /\ (LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 7) /\ c = 0)'
\* An argument that is a part of the action itself isn't kept, unless it was used as a value before.
Twice(c) == c /\ TLCSet(1, 7) /\ c
Conjunct == n = 0 /\ Twice(TLCGet(1) = 0) /\ n' = 1 /\ UNCHANGED s
Outer(c) == Twice(c)
Passing == n = 0 /\ Outer(TLCGet(1) = 0) /\ n' = 1 /\ UNCHANGED s
Valued(c) == c = TRUE /\ TLCSet(1, 7) /\ c
Known == n = 0 /\ Valued(TLCGet(1) = 0) /\ n' = 1 /\ UNCHANGED s
OuterValued(c) == Valued(c)
PassingKnown == n = 0 /\ OuterValued(TLCGet(1) = 0) /\ n' = 1 /\ UNCHANGED s
Within(c) == LET d == ~c IN d = FALSE /\ TLCSet(1, 7) /\ c
DefinedKnown == n = 0 /\ Within(TLCGet(1) = 0) /\ n' = 1 /\ UNCHANGED s
\* What is random is picked at each use too: the same eight times is one in 10^8.
Picked == /\ n = 0
          /\ \A i \in {1} : LET r == RandomElement(1..100) IN r = r /\ r = r /\ r = r /\ r = r
          /\ n' = 1
          /\ UNCHANGED s
\* The size of an operator changes nothing.
Long(c) == /\ c = 0
           /\ TLCSet(1, 7)
           /\ c = 0
           /\ {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25} # {}
LongPrimed == n = 0 /\ n' = 1 /\ UNCHANGED s /\ Long(TLCGet(1))'
LongEnabled == n = 0 /\ (ENABLED (IF Long(TLCGet(1)) THEN n' = 1 ELSE FALSE)) /\ n' = 1 /\ UNCHANGED s
\* An ENABLED that reads a register is worked out at each use.
Asked == n = 0 /\ LET e == ENABLED (n' = 1 /\ TLCGet(1) = 0) IN e /\ TLCSet(1, 7) /\ e /\ n' = 1 /\ UNCHANGED s
Outside == n = 0 /\ Kept(TLCGet(1)) /\ n' = 1 /\ UNCHANGED s
\* In an Init, and in a condition of one.
Start == s = {1} /\ TLCSet(1, 0) /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 3) /\ n \in 0..c
Tested == s = {1} /\ TLCSet(1, 0) /\ n = 1 /\ LET c == TLCGet(1) IN c = 0 /\ TLCSet(1, 3) /\ c = 0
\* An invariant keeps it for all its parts, in each state.
Step == n < 2 /\ n' = n + 1 /\ UNCHANGED s /\ TLCSet(1, TLCGet(1) + 1)
Parts == LET c == TLCGet(1) IN c \in {0, 8} /\ TLCSet(1, 7) /\ c \in {0, 8}
====

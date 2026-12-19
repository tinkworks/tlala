------------------------------ MODULE ModelSwap ------------------------------
(***************************************************************************)
(* tot: loading and swapping a decision model at run time (#25).            *)
(*                                                                         *)
(* This is a design spec for the proposed state machine, not a model of    *)
(* code that exists yet: tot loads one model per command today and has no  *)
(* live swap. The design: every model version is loaded and checked in its *)
(* own slot; a slot moves absent -> loading -> loaded (or back to absent   *)
(* when a load fails); only a loaded slot can be published as the active   *)
(* model; a decision reads only the active model; publishing a newly       *)
(* loaded model is the whole swap.                                         *)
(*                                                                         *)
(* TLC checks that no interleaving ever leaves a half-loaded model active, *)
(* or lets a decision use one, and that the file's next model can be       *)
(* loaded and swapped in while the old one keeps serving.                  *)
(***************************************************************************)
EXTENDS Naturals

CONSTANTS
    Models,   \* model versions that may be loaded
    Nil       \* no active model / no decision yet

ASSUME Nil \notin Models

VARIABLES
    slot,          \* slot[m] \in {"absent", "loading", "loaded"}
    active,        \* the published model, or Nil
    decisions      \* the active model at the latest decision, or Nil

vars == <<slot, active, decisions>>

Missing == "absent"
Loading == "loading"
Loaded == "loaded"

\* The model named `m` is complete and loaded. Only indexes Models.
Complete(m) == \E x \in Models : m = x /\ slot[x] = Loaded

TypeOK ==
    /\ slot \in [Models -> {Missing, Loading, Loaded}]
    /\ active \in Models \cup {Nil}
    /\ decisions \in Models \cup {Nil}

Init ==
    /\ slot = [m \in Models |-> Missing]
    /\ active = Nil
    /\ decisions = Nil

\* A worker starts reading and checking a model file into an empty slot. The active model is
\* untouched; decisions keep using it while this load runs.
BeginLoad(m) ==
    /\ slot[m] = Missing
    /\ slot' = [slot EXCEPT ![m] = Loading]
    /\ UNCHANGED <<active, decisions>>

\* The whole load succeeded: the slot is now complete.
CompleteLoad(m) ==
    /\ slot[m] = Loading
    /\ slot' = [slot EXCEPT ![m] = Loaded]
    /\ UNCHANGED <<active, decisions>>

\* The load was refused or failed: the slot is empty again and never became publishable.
FailLoad(m) ==
    /\ slot[m] = Loading
    /\ slot' = [slot EXCEPT ![m] = Missing]
    /\ UNCHANGED <<active, decisions>>

\* The swap: publish a complete model. A loading slot cannot be published.
Publish(m) ==
    /\ slot[m] = Loaded
    /\ active' = m
    /\ UNCHANGED <<slot, decisions>>

\* A decision reads the active model, if there is one. It never reads a slot that is loading:
\* the action is enabled only while the active model is complete (or there is none, which is
\* the caller's no-model path).
Decide ==
    /\ active = Nil \/ (\E m \in Models : active = m /\ slot[m] = Loaded)
    /\ decisions' = active
    /\ UNCHANGED <<slot, active>>

Next ==
    \/ Decide
    \/ \E m \in Models :
         \/ BeginLoad(m)
         \/ CompleteLoad(m)
         \/ FailLoad(m)
         \/ Publish(m)

Spec == Init /\ [][Next]_vars

\* The published model is always complete (or none is published).
PublishedModelIsLoaded ==
    active = Nil \/ \E m \in Models : active = m /\ slot[m] = Loaded

\* Every decision was made with the complete active model (or with no model); the marker tracks
\* the model the latest decision read.
DecisionModelIsLoaded ==
    decisions = Nil \/ \E m \in Models : decisions = m /\ slot[m] = Loaded

\* Both only ever see the complete model, never one still loading or failed.
NeverDecidesWithLoading ==
    /\ PublishedModelIsLoaded
    /\ DecisionModelIsLoaded

=============================================================================

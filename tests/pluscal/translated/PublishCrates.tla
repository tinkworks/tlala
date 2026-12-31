---------------------------- MODULE PublishCrates ----------------------------
\* A copy of spectra's verification/tla/PublishCrates.tla (MIT, Copyright 2026 Jason Pearson) without the two
\* lines of the translation.
(***************************************************************************)
(* scripts/publish-crates.sh driving `cargo publish --workspace --locked`  *)
(* against crates.io (#1228). The job can crash between any two steps and  *)
(* is then rerun from the start with an empty exclude list.                *)
(*                                                                         *)
(* Modeled:                                                                *)
(*  - cargo's pre-check names one included crate already in the index;    *)
(*    verification fails while an excluded dependency is not in the index *)
(*    yet; cargo refuses a run with every member excluded.                 *)
(*  - cargo uploads in dependency order and waits for a crate's            *)
(*    dependencies to show in the index first; the wait can time out.     *)
(*  - crates.io refuses a version it already has ("already uploaded"),    *)
(*    may answer 429, and shows uploads in the index after a lag.          *)
(*  - the script excludes the named crate and reruns cargo, sleeps and     *)
(*    reruns after a 429, gives up after MaxAttempts cargo runs, and is    *)
(*    done once every crate is excluded. Any other failure stops the job,  *)
(*    and the operator reruns it.                                          *)
(*                                                                         *)
(* Crashes and 429s share the budget MaxFaults: without a bound, a job     *)
(* that crashes forever never finishes. The properties are in              *)
(* MCPublishCrates.tla, which is frozen (verification/frozen.txt).         *)
(*                                                                         *)
(* The translation is not committed: scripts/tlc.sh translates the         *)
(* algorithm before every check, so the checked TLA+ always matches it.    *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Crates, Deps, MaxFaults, MaxAttempts

ASSUME Deps \in [Crates -> SUBSET Crates]
ASSUME MaxFaults \in Nat /\ MaxAttempts \in Nat \ {0}

\* What an earlier release can have left on crates.io: crates whose own version did not change,
\* each with its dependencies.
Closed == {S \in SUBSET Crates : \A c \in S : Deps[c] \subseteq S}

NoCrate == "none"

(* --algorithm PublishCrates
variables
    pre \in Closed,               \* already on crates.io before the release
    registry = pre,               \* versions crates.io holds
    index = pre,                  \* versions the index shows (lags registry)
    uploads = [c \in Crates |-> 0],
    faults = 0,
    succeeded = FALSE;

define
    \* The crates cargo may upload next: none of their dependencies is still to go.
    Ready(left) == {c \in left : Deps[c] \cap left = {}}
end define;

fair process Indexer = "index"
begin
Sync:
    while ~succeeded \/ index # registry do
        with c \in registry \ index do
            index := index \cup {c};
        end with;
    end while;
end process;

fair process Script = "script"
variables excludes = {}, attempt = 0, todo = {}, cur = NoCrate, named = NoCrate;
begin
\* A fresh job: the first run, or the operator's rerun after a crash or a failure.
Run:
    excludes := {};
    attempt := 0;
    todo := {};
    cur := NoCrate;
    named := NoCrate;
Attempt:
    either
        if attempt = MaxAttempts then
            goto Run;
        else
            attempt := attempt + 1;
            todo := Crates \ excludes;
        end if;
    or
        await faults < MaxFaults; faults := faults + 1; goto Run;
    end either;
Precheck:
    either
        \* "crate <name>@<version> already exists on crates.io index"
        await todo \cap index # {};
        with c \in todo \cap index do
            named := c;
        end with;
        goto Named;
    or
        \* Verification resolves excluded dependencies from the index; one not there yet fails it.
        await \E c \in todo : ~(Deps[c] \subseteq todo \cup index);
        goto Run;
    or
        await /\ todo \cap index = {}
              /\ \A c \in todo : Deps[c] \subseteq todo \cup index;
        \* cargo refuses a workspace with every member excluded.
        if todo = {} then
            goto Run;
        end if;
    or
        await faults < MaxFaults; faults := faults + 1; goto Run;
    end either;
Upload:
    while todo # {} do
        either
            with c \in Ready(todo) do
                cur := c;
            end with;
        or
            await faults < MaxFaults; faults := faults + 1; goto Run;
        end either;
Wait:
        either
            await Deps[cur] \subseteq index;
        or
            \* cargo's index wait timed out: the job fails.
            await ~(Deps[cur] \subseteq index);
            goto Run;
        or
            await faults < MaxFaults; faults := faults + 1; goto Run;
        end either;
Send:
        either
            if cur \in registry then
                \* "crate version `<version>` is already uploaded"
                named := cur;
                goto Named;
            else
                either
                    registry := registry \cup {cur};
                    uploads[cur] := uploads[cur] + 1;
                    todo := todo \ {cur};
                or
                    \* 429: cargo fails; the script sleeps and runs cargo again.
                    await faults < MaxFaults; faults := faults + 1; goto Attempt;
                end either;
            end if;
        or
            await faults < MaxFaults; faults := faults + 1; goto Run;
        end either;
    end while;
Succeed:
    either
        succeeded := TRUE;
        goto Finish;
    or
        await faults < MaxFaults; faults := faults + 1; goto Run;
    end either;
\* The script excludes the crate the failed cargo run named and runs cargo again.
Named:
    either
        if named \in excludes then
            \* "<name> is already published but was excluded; stopping"
            goto Run;
        elsif excludes \cup {named} = Crates then
            \* "every publishable crate is already on crates.io"
            excludes := excludes \cup {named};
            goto Succeed;
        else
            excludes := excludes \cup {named};
            goto Attempt;
        end if;
    or
        await faults < MaxFaults; faults := faults + 1; goto Run;
    end either;
Finish:
    skip;
end process;
end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "2efd7b70" /\ chksum(tla) = "95e9cd79")
VARIABLES pre, registry, index, uploads, faults, succeeded, pc

(* define statement *)
Ready(left) == {c \in left : Deps[c] \cap left = {}}

VARIABLES excludes, attempt, todo, cur, named

vars == << pre, registry, index, uploads, faults, succeeded, pc, excludes, 
           attempt, todo, cur, named >>

ProcSet == {"index"} \cup {"script"}

Init == (* Global variables *)
        /\ pre \in Closed
        /\ registry = pre
        /\ index = pre
        /\ uploads = [c \in Crates |-> 0]
        /\ faults = 0
        /\ succeeded = FALSE
        (* Process Script *)
        /\ excludes = {}
        /\ attempt = 0
        /\ todo = {}
        /\ cur = NoCrate
        /\ named = NoCrate
        /\ pc = [self \in ProcSet |-> CASE self = "index" -> "Sync"
                                        [] self = "script" -> "Run"]

Sync == /\ pc["index"] = "Sync"
        /\ IF ~succeeded \/ index # registry
              THEN /\ \E c \in registry \ index:
                        index' = (index \cup {c})
                   /\ pc' = [pc EXCEPT !["index"] = "Sync"]
              ELSE /\ pc' = [pc EXCEPT !["index"] = "Done"]
                   /\ index' = index
        /\ UNCHANGED << pre, registry, uploads, faults, succeeded, excludes, 
                        attempt, todo, cur, named >>

Indexer == Sync

Run == /\ pc["script"] = "Run"
       /\ excludes' = {}
       /\ attempt' = 0
       /\ todo' = {}
       /\ cur' = NoCrate
       /\ named' = NoCrate
       /\ pc' = [pc EXCEPT !["script"] = "Attempt"]
       /\ UNCHANGED << pre, registry, index, uploads, faults, succeeded >>

Attempt == /\ pc["script"] = "Attempt"
           /\ \/ /\ IF attempt = MaxAttempts
                       THEN /\ pc' = [pc EXCEPT !["script"] = "Run"]
                            /\ UNCHANGED << attempt, todo >>
                       ELSE /\ attempt' = attempt + 1
                            /\ todo' = Crates \ excludes
                            /\ pc' = [pc EXCEPT !["script"] = "Precheck"]
                 /\ UNCHANGED faults
              \/ /\ faults < MaxFaults
                 /\ faults' = faults + 1
                 /\ pc' = [pc EXCEPT !["script"] = "Run"]
                 /\ UNCHANGED <<attempt, todo>>
           /\ UNCHANGED << pre, registry, index, uploads, succeeded, excludes, 
                           cur, named >>

Precheck == /\ pc["script"] = "Precheck"
            /\ \/ /\ todo \cap index # {}
                  /\ \E c \in todo \cap index:
                       named' = c
                  /\ pc' = [pc EXCEPT !["script"] = "Named"]
                  /\ UNCHANGED faults
               \/ /\ \E c \in todo : ~(Deps[c] \subseteq todo \cup index)
                  /\ pc' = [pc EXCEPT !["script"] = "Run"]
                  /\ UNCHANGED <<faults, named>>
               \/ /\ /\ todo \cap index = {}
                     /\ \A c \in todo : Deps[c] \subseteq todo \cup index
                  /\ IF todo = {}
                        THEN /\ pc' = [pc EXCEPT !["script"] = "Run"]
                        ELSE /\ pc' = [pc EXCEPT !["script"] = "Upload"]
                  /\ UNCHANGED <<faults, named>>
               \/ /\ faults < MaxFaults
                  /\ faults' = faults + 1
                  /\ pc' = [pc EXCEPT !["script"] = "Run"]
                  /\ named' = named
            /\ UNCHANGED << pre, registry, index, uploads, succeeded, excludes, 
                            attempt, todo, cur >>

Upload == /\ pc["script"] = "Upload"
          /\ IF todo # {}
                THEN /\ \/ /\ \E c \in Ready(todo):
                                cur' = c
                           /\ pc' = [pc EXCEPT !["script"] = "Wait"]
                           /\ UNCHANGED faults
                        \/ /\ faults < MaxFaults
                           /\ faults' = faults + 1
                           /\ pc' = [pc EXCEPT !["script"] = "Run"]
                           /\ cur' = cur
                ELSE /\ pc' = [pc EXCEPT !["script"] = "Succeed"]
                     /\ UNCHANGED << faults, cur >>
          /\ UNCHANGED << pre, registry, index, uploads, succeeded, excludes, 
                          attempt, todo, named >>

Wait == /\ pc["script"] = "Wait"
        /\ \/ /\ Deps[cur] \subseteq index
              /\ pc' = [pc EXCEPT !["script"] = "Send"]
              /\ UNCHANGED faults
           \/ /\ ~(Deps[cur] \subseteq index)
              /\ pc' = [pc EXCEPT !["script"] = "Run"]
              /\ UNCHANGED faults
           \/ /\ faults < MaxFaults
              /\ faults' = faults + 1
              /\ pc' = [pc EXCEPT !["script"] = "Run"]
        /\ UNCHANGED << pre, registry, index, uploads, succeeded, excludes, 
                        attempt, todo, cur, named >>

Send == /\ pc["script"] = "Send"
        /\ \/ /\ IF cur \in registry
                    THEN /\ named' = cur
                         /\ pc' = [pc EXCEPT !["script"] = "Named"]
                         /\ UNCHANGED << registry, uploads, faults, todo >>
                    ELSE /\ \/ /\ registry' = (registry \cup {cur})
                               /\ uploads' = [uploads EXCEPT ![cur] = uploads[cur] + 1]
                               /\ todo' = todo \ {cur}
                               /\ pc' = [pc EXCEPT !["script"] = "Upload"]
                               /\ UNCHANGED faults
                            \/ /\ faults < MaxFaults
                               /\ faults' = faults + 1
                               /\ pc' = [pc EXCEPT !["script"] = "Attempt"]
                               /\ UNCHANGED <<registry, uploads, todo>>
                         /\ named' = named
           \/ /\ faults < MaxFaults
              /\ faults' = faults + 1
              /\ pc' = [pc EXCEPT !["script"] = "Run"]
              /\ UNCHANGED <<registry, uploads, todo, named>>
        /\ UNCHANGED << pre, index, succeeded, excludes, attempt, cur >>

Succeed == /\ pc["script"] = "Succeed"
           /\ \/ /\ succeeded' = TRUE
                 /\ pc' = [pc EXCEPT !["script"] = "Finish"]
                 /\ UNCHANGED faults
              \/ /\ faults < MaxFaults
                 /\ faults' = faults + 1
                 /\ pc' = [pc EXCEPT !["script"] = "Run"]
                 /\ UNCHANGED succeeded
           /\ UNCHANGED << pre, registry, index, uploads, excludes, attempt, 
                           todo, cur, named >>

Named == /\ pc["script"] = "Named"
         /\ \/ /\ IF named \in excludes
                     THEN /\ pc' = [pc EXCEPT !["script"] = "Run"]
                          /\ UNCHANGED excludes
                     ELSE /\ IF excludes \cup {named} = Crates
                                THEN /\ excludes' = (excludes \cup {named})
                                     /\ pc' = [pc EXCEPT !["script"] = "Succeed"]
                                ELSE /\ excludes' = (excludes \cup {named})
                                     /\ pc' = [pc EXCEPT !["script"] = "Attempt"]
               /\ UNCHANGED faults
            \/ /\ faults < MaxFaults
               /\ faults' = faults + 1
               /\ pc' = [pc EXCEPT !["script"] = "Run"]
               /\ UNCHANGED excludes
         /\ UNCHANGED << pre, registry, index, uploads, succeeded, attempt, 
                         todo, cur, named >>

Finish == /\ pc["script"] = "Finish"
          /\ TRUE
          /\ pc' = [pc EXCEPT !["script"] = "Done"]
          /\ UNCHANGED << pre, registry, index, uploads, faults, succeeded, 
                          excludes, attempt, todo, cur, named >>

Script == Run \/ Attempt \/ Precheck \/ Upload \/ Wait \/ Send \/ Succeed
             \/ Named \/ Finish

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == Indexer \/ Script
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ WF_vars(Indexer)
        /\ WF_vars(Script)

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION 
=============================================================================

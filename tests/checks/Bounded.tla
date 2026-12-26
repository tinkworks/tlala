------------------------------ MODULE Bounded ------------------------------
\* Loops over the subsets of a set whose bodies begin with what each subset is in, or what is in it.
EXTENDS Integers, FiniteSets
VARIABLES sent, got

All == (1..3) \X {"a", "b"}
Init == sent = {} /\ got = {}
Send == \E i \in 1..3, v \in {"a", "b"} : sent' = sent \cup {<<i, v>>} /\ got' = got
Get == \E new \in SUBSET All : /\ new \subseteq sent
                               /\ got \subseteq new
                               /\ Cardinality(new) < 4
                               /\ got' = new
                               /\ sent' = sent
Next == Send \/ Get

\* Each with the bounds after something else too, so that all subsets are gone through.
Same == /\ \A s \in SUBSET sent : s \subseteq got => got \cup s = got
        /\ (\E s \in SUBSET sent : got \subseteq s /\ Cardinality(s) = 4) <=> (\E s \in SUBSET sent : Cardinality(s) = 4 /\ got \subseteq s)
        /\ (CHOOSE s \in SUBSET sent : got \subseteq s) = (CHOOSE s \in SUBSET sent : TRUE /\ got \subseteq s)
        /\ (CHOOSE s \in SUBSET sent : got \subseteq s) = got
\* What each element is bounds a subset too.
Each == /\ \A s \in SUBSET sent : (\A m \in s : m[1] < 3) /\ got \subseteq s => \A m \in got : m[1] < 3
        /\ (CHOOSE s \in SUBSET sent : (\A m \in s : m \in got) /\ (\A m \in got : m \in s)) = got
\* TLC asks this of `<<1, "a">>`, and it fails.
Fails == sent = {} \/ \E s \in SUBSET sent : (\A m \in s : m[1] = "a") /\ s # {}
\* Nothing is between these, so what comes after isn't asked.
None == ~\E s \in SUBSET sent : {<<4, "a">>} \subseteq s /\ s = 5
\* A bound that TLC never asks for, as `got` isn't in the first subset, and the only one.
Unasked == sent = {} => ~\E s \in SUBSET sent : {1} \subseteq s /\ s \subseteq CHOOSE t \in {} : TRUE
\* The first subset is in any set, and the next one can't be compared with what is in this one.
Found == \E s \in SUBSET sent : s \subseteq {1} /\ s = {}
Wrong == ~\E s \in SUBSET sent : s \subseteq {1} /\ s # {}
\* The record is in the set, but looking for it in `{<<1, 2>>}` fails.
Unlike == \A s \in SUBSET {[a |-> 1], <<1, 2>>} : {[a |-> 1 + 0 * Cardinality(sent)]} \subseteq s => TRUE
Never == ~\E s \in SUBSET sent : got \subseteq s /\ s \subseteq got /\ Cardinality(s) = 3
=============================================================================

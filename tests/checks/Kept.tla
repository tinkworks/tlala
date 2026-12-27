-------------------------------- MODULE Kept --------------------------------
\* Filters of the subsets of a set whose tests begin with what each subset is in, or what is in it.
EXTENDS Integers, FiniteSets
VARIABLES edges, got

Nodes == 1..3
Pairs(E) == \A e \in E : Cardinality(e) = 2
Init == /\ edges \in {E \in SUBSET (SUBSET Nodes) : \A e \in E : Cardinality(e) = 2}
        /\ got = {}
Next == \E new \in {E \in SUBSET edges : got \subseteq E /\ E # got} : got' = new /\ edges' = edges

\* Each with the bounds after something else too, so that all subsets are gone through.
Same == /\ {E \in SUBSET edges : got \subseteq E} = {E \in SUBSET edges : TRUE /\ got \subseteq E}
        /\ {E \in SUBSET edges : E \subseteq got /\ E # {}} = {E \in SUBSET edges : E # {} /\ E \subseteq got}
        /\ Cardinality({E \in SUBSET edges : got \subseteq E /\ Cardinality(E) < 3})
             = Cardinality({E \in SUBSET edges : Cardinality(E) < 3 /\ got \subseteq E})
\* The first that passes, in the order of all subsets.
First == edges # {} => (CHOOSE E \in {F \in SUBSET edges : got \subseteq F /\ F # {}} : TRUE)
                         = (CHOOSE E \in {F \in SUBSET edges : F # {} /\ got \subseteq F} : TRUE)
\* Asked about a value that is in it, and about one that isn't.
Member == /\ edges \in {E \in SUBSET (SUBSET Nodes) : (\A e \in E : Cardinality(e) = 2) /\ got \subseteq E}
          /\ got # edges => got \notin {E \in SUBSET (SUBSET Nodes) : edges \subseteq E /\ E # {}}
\* Nothing is between these, so what comes after isn't asked.
None == {E \in SUBSET edges : {{4}} \subseteq E /\ E = 5} = {}
\* A subset that fails the first test isn't asked the next one, and one that passes is, and fails.
Fails == {E \in SUBSET edges : got \subseteq E /\ (E = edges /\ got = edges => E = 5)} # {}
\* TLC asks this of a set of numbers, and it fails.
Wrong == {E \in SUBSET edges : (\A e \in E : e[1] = 2) /\ E # {}} = {}
Never == \A E \in {F \in SUBSET edges : got \subseteq F /\ F \subseteq got} : Cardinality(E) < 2
=============================================================================

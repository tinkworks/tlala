---- MODULE SubsetInfinite ----
\* A subset of an infinite record set, as mek's Provenance.tla writes TypeOK. TLC checks membership
\* without enumerating the set; it holds in every state.
EXTENDS Naturals
VARIABLE r
Init == r = {}
Next == r' = r
Spec == Init /\ [][Next]_r
TypeOK == r \subseteq [idx : Nat \ {0}, entry : {1}]
====

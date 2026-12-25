---- MODULE Seen ----
EXTENDS Naturals, TLC
\* Strings, model values and fields are in the order in which they are first met, not by name.
CONSTANT P
VARIABLES x, p, r
zz == 0
Init == /\ x = CHOOSE s \in {"idle", "busy"} : TRUE
        /\ p = CHOOSE q \in P : TRUE
        /\ r = CHOOSE k \in DOMAIN [mm |-> 1, kk |-> 2] : TRUE
Next == UNCHANGED <<x, p, r>>
Idle == x = "idle"
Config == \A q \in P : p = q => ToString(P) = "{pb, pa}"
Field == r = "mm"
Named == (CHOOSE s \in {"aa", "zz"} : TRUE) = "zz"
Shown == ToString([zeta |-> 1, alpha |-> 2]) = "[zeta |-> 1, alpha |-> 2]"
Listed == ToString({"later", "sooner", "idle"}) = ToString({"idle", "later", "sooner"})
Records == (CHOOSE t \in [nn : {"v2", "v1"}, cc : {0}] : TRUE).nn = "v2" 
====

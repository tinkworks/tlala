---- MODULE ScopeValueless ----
\* A definition that reads a constant which the config gives no value isn't one that TLC works out before the first state:
\* it fails to, and so looks the other constants that it reads up where it is used, where an instance has its own.
EXTENDS ScopeValuelessA, TLC
VARIABLE x
Z == INSTANCE ScopeValuelessC WITH c <- 5, k2 <- 2
Y == INSTANCE ScopeValuelessA WITH c <- 5
Init == x = 1
Next == UNCHANGED x
Kept == <<Z!G, Z!Listed, Z!InLet, Y!I!J!Q>> = <<<<2, <<4, 5>>>>, <<{2, 5}, <<2, <<4, 5>>>>>>, <<2, <<6, 5>>>>, <<5, 25>>>>
NotKept == x = 0 \/ ~Kept
====

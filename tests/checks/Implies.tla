---- MODULE Implies ----
EXTENDS Naturals
\* `=>` in `Init` and in an action: where the condition is false there is one way, which says nothing.
VARIABLES x, y
Init == x \in {0, 1} /\ (x = 0 => y = 1) /\ (x # 0 => y = 2)
Next == /\ (x = 0 => x' = 1 /\ y' = 2)
        /\ (x = 1 => x' = 0 /\ y' = 1)
Inv == y = x + 1
Low == y < 2
Act == x = 0 => x' = 1
Named == [][Act]_<<x, y>>
Able == ENABLED (x = 7 => x' = 1)
Unset == x = 7 => x' = 1
====

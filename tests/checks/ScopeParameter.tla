---- MODULE ScopeParameter ----
\* The `WITH` of an instance with an argument is read as it is where the instance is used (#230).
EXTENDS ScopeConsts
VARIABLE x
I(p) == INSTANCE ScopeCountOnly WITH n <- <<p, c>>
F(p) == INSTANCE ScopeFixed WITH n <- <<p, c>>
---- MODULE Mid ----
EXTENDS ScopeConsts
Got == <<I(1)!Count, F(2)!Count>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<<<1, 4>>, <<2, 4>>>>
NotKept == x = 0 \/ ~Kept
====

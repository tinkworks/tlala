---- MODULE ScopeExtended ----
\* The same where the module around has the unnamed instance, and an unnamed instance of a nested module.
EXTENDS ScopeVars
VARIABLE z
INSTANCE ScopeNaming WITH x <- z
Plain == x
---- MODULE Mid ----
EXTENDS ScopeNaming
Got == B!Bv
====
---- MODULE Unnamed ----
EXTENDS ScopeVars
Seen == <<x, Plain>>
====
J == INSTANCE Mid WITH x <- 4
INSTANCE Unnamed WITH x <- 5
Init == x = 1 /\ z = 2
Next == UNCHANGED <<x, z>>
Kept == <<J!Got, J!B!Bv, B!Bv, Seen, Plain>> = <<4, 4, 2, <<5, 5>>, 1>>
====

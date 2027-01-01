---- MODULE ScopeInstanced ----
\* What a nested module extends counts before what is around it, unnamed instances in there too.
EXTENDS ScopeCopying
---- MODULE Mid ----
EXTENDS ScopeCopying
Got == B!Bv
====
J == INSTANCE Mid WITH w <- 4
Init == w = 1
Next == UNCHANGED w
Kept == <<J!Got, J!B!Bv, B!Bv>> = <<4, 4, 1>>
====

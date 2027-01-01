---- MODULE ScopeKept ----
\* Definitions around a nested module that reach a constant through an instance: those without arguments keep what the
\* spec's own module has, and the others have what the nested module has for it.
EXTENDS ScopeHolds
VARIABLE z
D == <<z, N!Bv, Held, Nested, Of(1)>>
---- MODULE Mid ----
EXTENDS ScopeHolds
Got == D
====
J == INSTANCE Mid WITH c <- 4
Init == z = 1
Next == UNCHANGED z
Kept == <<J!Got, D>> = <<<<1, 1, 1, 1, <<1, 1, 1, 4>>>>, <<1, 1, 1, 1, <<1, 1, 1, 1>>>>>>
====

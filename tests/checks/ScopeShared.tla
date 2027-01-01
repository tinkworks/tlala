---- MODULE ScopeShared ----
\* A named instance's definition without arguments, in a module that a nested one extends, is worked out once, with the
\* spec's constant (#223). So is one of a module that no instance names and that only the nested one extends, and a copy
\* of one that an instance in the spec's module makes, with what that puts.
EXTENDS ScopeNamedK
VARIABLE x
---- MODULE M ----
EXTENDS ScopeNamedK
VARIABLE z
Z == <<I0!F[1], I0!A, z>>
====
I == INSTANCE M WITH c <- 4, z <- x
---- MODULE Mid ----
EXTENDS ScopeOnce
Got == <<CD, CE(0), CF>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == <<I!Z, J!Got, J!CD>> = <<<<1, 1, 1>>, <<1, 4, 1>>, 4>>
NotKept == x = 0 \/ ~Kept
====

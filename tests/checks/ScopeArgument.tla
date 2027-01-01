---- MODULE ScopeArgument ----
\* An operator with an argument, read through an instance from a nested module, reads definitions without arguments of
\* the instanced module with what is there for its constant (#222). `I!Top` read by itself is the spec's module's.
EXTENDS ScopeConsts, Naturals
VARIABLE x
I == INSTANCE ScopeLim WITH max <- c
---- MODULE Mid ----
EXTENDS ScopeConsts
Got == <<I!Within(3), I!LetTop(0), I!Top, I!F[1]>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 3
Next == UNCHANGED x
Kept == J!Got = <<<<TRUE, 5>>, <<0, 5>>, 2, 2>>
NotKept == x = 0 \/ ~Kept
====

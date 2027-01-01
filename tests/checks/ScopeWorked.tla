---- MODULE ScopeWorked ----
\* A constant that a nested module has something else for is that in the definitions around it too, but for those without
\* arguments that read no variable: TLC works those out before the first state, with what the spec's own module has.
EXTENDS ScopeConsts, ScopeVars
Alone == c
State == <<c, x>>
Again == State
With(a) == <<a, c>>
Through(a) == Alone
I == INSTANCE ScopeInner
---- MODULE Mid ----
EXTENDS ScopeConsts, ScopeVars
Got == <<c, Alone, State, Again, With(2), Through(2)>>
Instanced == <<I!Alone, I!With(8), I!Deeper!Bv, I!With(I!Alone)>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<4, 1, <<4, 1>>, <<4, 1>>, <<2, 4>>, 1>>
Instanced == J!Instanced = <<1, <<8, 4>>, 1, <<1, 4>>>>
====

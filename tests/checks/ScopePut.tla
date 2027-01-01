---- MODULE ScopePut ----
\* An instance that puts a constant in place of a variable reads no variable: TLC works out a definition without
\* arguments that reads it before the first state, with the constant of the spec's own module.
EXTENDS ScopeConsts, Naturals
VARIABLE x
I == INSTANCE ScopeCounter WITH n <- c
More == INSTANCE ScopeCounter WITH n <- c + 2
Small == I!Small
Of(a) == I!Small
Fun[a \in {1}] == I!Small
Both == <<More!Small, More!Count>>
---- MODULE Mid ----
EXTENDS ScopeConsts, Naturals
Got == <<I!Small, I!Count, Small, Of(0), Fun[1], Both, More!Count, c>>
====
J == INSTANCE Mid WITH c <- 4
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<TRUE, 1, TRUE, TRUE, TRUE, <<FALSE, 3>>, 3, 4>>
====

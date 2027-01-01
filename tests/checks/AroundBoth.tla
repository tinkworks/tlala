---- MODULE AroundBoth ----
\* A nested module that extends one that names an instance as one around it is named: what it extends counts first, in its
\* order, and the one around still gives the names that those lack.
VARIABLE x
I == INSTANCE AroundFoo
---- MODULE Mid ----
EXTENDS AroundNaming
Got == <<I!Foo, I!Bar>>
====
---- MODULE Twice ----
EXTENDS AroundNaming, AroundRenaming
Got == <<I!Foo, I!Bar>>
====
J == INSTANCE Mid
K == INSTANCE Twice
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<"foo", "bar">>
Later == K!Got = <<"another", "bar">>
====

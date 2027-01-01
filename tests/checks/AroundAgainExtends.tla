---- MODULE AroundAgainExtends ----
\* As AroundAgain, where the one around is extended.
EXTENDS AroundNaming
VARIABLE x
---- MODULE Mid ----
Early == I!Bar
I == INSTANCE AroundAnother
Got == <<Early, I!Foo, I!Bar>>
====
J == INSTANCE Mid
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<"bar", "another", "bar">>
====

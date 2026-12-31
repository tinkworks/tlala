---- MODULE AroundDeclared ----
\* A module written beside the one that has its instance reads what that one has of the declarations they share: where
\* that one extends the module that declares them and is instanced, what the instance puts in their place.
EXTENDS AroundVars
---- MODULE Leaf ----
Seen == <<x, C, D>>
====
---- MODULE Mid ----
EXTENDS AroundVars
I == INSTANCE Leaf
Got == I!Seen
---- MODULE Within ----
K == INSTANCE Leaf
Inward == K!Seen
====
W == INSTANCE Within
Deeper == W!Inward
====
J == INSTANCE Mid WITH x <- 4, C <- 5
\* The same where the module that both are written in is instanced too.
---- MODULE Outer ----
EXTENDS AroundVars
---- MODULE Inner ----
Seen == <<x, C, D>>
====
---- MODULE Holder ----
EXTENDS AroundVars
I == INSTANCE Inner
Got == I!Seen
====
H == INSTANCE Holder WITH x <- 6, C <- 7
Got == H!Got
====
A == INSTANCE Outer WITH x <- 8, C <- 9
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<4, 5, <<4, 5>>>>
Further == J!Deeper = <<4, 5, <<4, 5>>>>
Instanced == A!Got = <<6, 7, <<6, 7>>>>
====

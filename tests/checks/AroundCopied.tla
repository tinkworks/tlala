---- MODULE AroundCopied ----
\* What an unnamed INSTANCE has of a definition is another one than what EXTENDS has: where the module around a nested
\* one has the first, and the one with the instance the second, the nested module reads the first.
VARIABLE y
INSTANCE AroundShared WITH x <- 5
---- MODULE Leaf ----
Seen == <<D, N!R>>
====
---- MODULE Mid ----
EXTENDS AroundShared
I == INSTANCE Leaf
Got == I!Seen
====
J == INSTANCE Mid WITH x <- 4
Init == y = 1
Next == UNCHANGED y
Kept == J!Got = <<5, 5>>
====

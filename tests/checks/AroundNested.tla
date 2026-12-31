---- MODULE AroundNested ----
\* What an unnamed INSTANCE gives a nested module doesn't take the place of what is around it where it starts.
EXTENDS Naturals
INSTANCE AroundOuter
VARIABLE x
Two == 5
Plus(a, b) == 0
---- MODULE Nested ----
INSTANCE AroundGiven
Within == <<Two, Nine, Plus(1, 1), Later, Named>>
Own == 3
---- MODULE Deep ----
LOCAL INSTANCE AroundMore
Under == <<Two, Own>>
====
D == INSTANCE Deep
Both == D!Under
====
\* What it extends does take the place.
---- MODULE Extending ----
EXTENDS AroundGiven
Within == <<Two, Nine, Plus(1, 1), Later, Named>>
====
\* What is only after the nested module is not around it, and neither is an instance that the module around it has
\* from another, where a definition takes its place.
Later == 5
Named == 5
N == INSTANCE Nested
E == INSTANCE Extending
Init == x = 0
Next == x' = 1 - x
Kept == x \in {0, 1} /\ N!Within = <<5, 9, 0, 2, 2>>
Deeper == N!Both = <<5, 3>>
Extended == E!Within = <<2, 2, 2, 2, 2>>
====

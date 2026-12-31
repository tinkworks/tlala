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
\* A module beside the nested one has the instance and extends other definitions of the names around both: the nested
\* module reads those around it, not those beside it.
---- MODULE Beside ----
EXTENDS AroundMore
M == INSTANCE Nested
Got == <<M!Within, M!Both, Two>>
====
B == INSTANCE Beside
\* The same further in, in a module that is instanced with a variable of its own.
---- MODULE Holder ----
VARIABLE u
---- MODULE Inner ----
Seen == <<u, Two>>
====
---- MODULE Other ----
EXTENDS AroundMore
I == INSTANCE Inner
Got == <<I!Seen, Two>>
====
O == INSTANCE Other
Got == O!Got
====
H == INSTANCE Holder WITH u <- x + 10
\* A nested module extends what the module around it extends too, and is instanced with another variable: what is written
\* in the extended module reads the nested one's own, also where it extends another that only has it around.
---- MODULE Vary ----
VARIABLE v
---- MODULE Reader ----
Seen == v
====
====
---- MODULE Twice ----
EXTENDS Vary
---- MODULE Plain ----
Unused == 1
====
---- MODULE Only ----
EXTENDS Vary
K == INSTANCE Reader
Got == <<v, K!Seen>>
====
---- MODULE Before ----
EXTENDS Plain, Vary
K == INSTANCE Reader
Got == <<v, K!Seen>>
====
---- MODULE After ----
EXTENDS Vary, Plain
K == INSTANCE Reader
Got == <<v, K!Seen>>
====
P == INSTANCE Only WITH v <- v + 10
Q == INSTANCE Before WITH v <- v + 10
R == INSTANCE After WITH v <- v + 10
Got == <<P!Got, Q!Got, R!Got>>
====
T == INSTANCE Twice WITH v <- x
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
Sibling == B!Got = <<<<5, 9, 0, 2, 2>>, <<5, 3>>, 7>>
Further == H!Got = <<<<x + 10, 5>>, 7>>
Again == T!Got = <<<<x + 10, x + 10>>, <<x + 10, x + 10>>, <<x + 10, x + 10>>>>
====

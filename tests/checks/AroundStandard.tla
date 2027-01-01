---- MODULE AroundStandard ----
\* A nested module with the name of a standard one is the one that the name stands for.
EXTENDS AroundNaturals
VARIABLE x
\* One that comes with an `EXTENDS`.
I == INSTANCE Naturals
---- MODULE Sequences ----
Len(s) == <<s, x>>
Head(s) == 7
====
S == INSTANCE Sequences
\* By way of an `EXTENDS`, and with the names of the standard one free for others.
---- MODULE User ----
EXTENDS Sequences
Tail(s) == Len(Head(s))
====
U == INSTANCE User
\* One of those that only proofs use.
---- MODULE TLAPS ----
Said == 9
====
T == INSTANCE TLAPS
\* The standard one, in a file without one of its own.
P == INSTANCE AroundPlain
Init == x = 0
Next == x' = P!Other(x)
Extended == <<I!Nat, I!+(1, 2), Sum>> = <<5, <<2, 1>>, <<4, 3>>>>
Own == S!Len(3) = <<3, x>> /\ S!Head(<<1>>) = 7
Further == U!Tail(<<1>>) = <<7, x>>
Proofs == T!Said = 9
Plain == P!Sum = 7 /\ x \in P!Numbers
====

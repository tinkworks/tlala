---- MODULE Inherited ----
\* A module nested in one that is extended comes with it, before a file of its name, and by way of others too.
EXTENDS InheritedChain, Naturals
VARIABLE x
M == INSTANCE InheritedNested
U == INSTANCE User
R == INSTANCE InheritedFile
InLet == LET L == INSTANCE InheritedNested IN L!Two
\* What a nested module extends comes before what is around it, and only in it.
---- MODULE Around ----
N == INSTANCE InheritedNested
====
---- MODULE Nearer ----
EXTENDS InheritedOther
N == INSTANCE InheritedNested
====
---- MODULE First ----
EXTENDS InheritedOther, InheritedOuter
N == INSTANCE InheritedNested
====
---- MODULE Extending ----
EXTENDS InheritedNested
====
A == INSTANCE Around
B == INSTANCE Nearer
E == INSTANCE First
G == INSTANCE Extending
\* In an instance it reads what that has for the constants around it.
P == INSTANCE InheritedChain WITH K <- <<K, 1>>
S == INSTANCE InheritedSet WITH K <- 10
Init == x = 0
Next == x' = 1 - x
Named == M!Two = <<7, <<7>>>> /\ U!Got = M!Two /\ InLet = M!Two /\ C!Two = M!Two
File == R!FromFile = 222
Scopes == A!N!Two = M!Two /\ B!N!Two = 22 /\ E!N!Two = 22 /\ G!Two = M!Two
Instances == P!C!One = <<<<7, 1>>>> /\ S!One = <<10>> /\ S!D = <<10>>
====

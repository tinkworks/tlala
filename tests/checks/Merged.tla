---- MODULE Merged ----
\* Instances that share a name with one that an unnamed instance has: of two operators `I!Op` the first counts.
EXTENDS Naturals
VARIABLE x

---- MODULE Defined ----
INSTANCE MergedHas
I == 5
Own == I + 1
====
---- MODULE Hidden ----
INSTANCE MergedHas
LOCAL I == 5
Own == I + 1
====
---- MODULE After ----
INSTANCE MergedHas
I == INSTANCE MergedTwo
====
---- MODULE Before ----
I == INSTANCE MergedTwo
INSTANCE MergedHas
====
D == INSTANCE Defined
H == INSTANCE Hidden
A == INSTANCE After
B == INSTANCE Before

Init == x = 0
Next == x' = 1 - x

Is(a, b) == x \in {0, 1} /\ a = b
ADefinition == Is(<<D!I, D!Own>>, <<5, 6>>)
ALocalOne == Is(<<H!Own, H!I!Both, H!I!One>>, <<6, 1, 11>>)
AnInstanceAfter == Is(<<A!I!Both, A!I!One, A!I!Two>>, <<1, 11, 22>>)
AnInstanceBefore == Is(<<B!I!Both, B!I!One, B!I!Two>>, <<2, 11, 22>>)
\* `I!Both` is still MergedOne's.
NotTheFirst == Is(A!I!Both, 2)
====

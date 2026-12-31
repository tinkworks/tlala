---- MODULE MergedNested ----
\* What is around a nested module comes before what is in it.
EXTENDS Naturals
INSTANCE MergedHas
VARIABLE x
---- MODULE Nested ----
I == INSTANCE MergedTwo
Within == <<I!Both, I!One, I!Two>>
====
N == INSTANCE Nested
Init == x = 0
Next == x' = 1 - x
First == x \in {0, 1} /\ N!Within = <<1, 11, 22>>
====

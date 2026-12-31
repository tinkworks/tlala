---- MODULE MergedLet ----
\* The instance that a `LET` names comes after what the module has under that name.
EXTENDS Naturals
INSTANCE MergedHas
VARIABLE x
V == INSTANCE MergedValue
Init == x = 0
Next == x' = 1 - x
First == x \in {0, 1} /\ LET I == INSTANCE MergedTwo IN <<I!Both, I!One, I!Two>> = <<1, 11, 22>>
Second == x \in {0, 1} /\ LET I == INSTANCE MergedTwo IN I!Both = 2
Value == x \in {0, 1} /\ V!I = 5
====

---- MODULE ScopeReplaced ----
\* A constant that the config replaces is the same wherever it is looked up, through an instance too.
EXTENDS ScopeReplacedBase
NodeDef == {1, 2}
HashDef(a) == <<a>>
Init == x = 2
Next == UNCHANGED x
Kept == <<Size, Node, Hash(1), Two>> = <<3, {1, 2}, <<1>>, <<3, 3, <<3>>>>>>
NotKept == x # 2 \/ ~Kept
====

---- MODULE ScopeAbove ----
EXTENDS ScopeAround
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Kept == J!Got = <<2, 1>>
NotKept == x # 1 \/ ~Kept
====

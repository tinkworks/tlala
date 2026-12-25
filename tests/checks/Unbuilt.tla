---- MODULE Unbuilt ----
EXTENDS Naturals
CONSTANT S
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == 1 \notin S
====

---- MODULE InheritedOuter ----
CONSTANT K
D == <<K>>
---- MODULE InheritedNested ----
Two == <<K, D>>
One == <<K>>
====
---- MODULE User ----
M == INSTANCE InheritedNested
Got == M!Two
====
====

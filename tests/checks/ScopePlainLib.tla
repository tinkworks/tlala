---- MODULE ScopePlainLib ----
CONSTANT k
---- MODULE Inside ----
P == k
Q == P
====
I == INSTANCE Inside
====

---- MODULE TheoremAfterNested ----
---- MODULE Inner ----
Z == 1
====
THEOREM TRUE
---- MODULE Inner2 ----
Z == 1
====
----
THEOREM T == TRUE
---- MODULE Inner3 ----
Z == 1
====
ASSUME A == TRUE
LEMMA L == TRUE
====

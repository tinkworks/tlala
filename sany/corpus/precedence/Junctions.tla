---- MODULE Junctions ----
\* A bullet's item is an expression of its own: `\/` in a list of `/\` items, and `/\` in a list
\* of `\/` items, isn't a precedence conflict (#30). SANY and tlala both parse it.
A ==
  /\ a \/ b
  /\ c
  /\ \/ d /\ e
     \/ f
B ==
  \/ a /\ b
  \/ c => d
C == a \/ /\ b
          /\ c
====

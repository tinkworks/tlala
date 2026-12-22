---- MODULE BadJunctionItemConflict ----
\* Inside one bullet's item, `\/` then `/\` is a precedence conflict, as anywhere else (#30).
A ==
  /\ a
  /\ c \/ d /\ e
====

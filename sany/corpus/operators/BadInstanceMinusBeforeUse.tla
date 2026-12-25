---- MODULE BadInstanceMinusBeforeUse ----
Y == 1
INSTANCE M WITH x <- -
USE Y
====

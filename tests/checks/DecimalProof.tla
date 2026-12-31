---- MODULE DecimalProof ----
\* What only a proof says is not for TLC, so a decimal number there is no error: nor is one in an `ASSUME ... PROVE`.
EXTENDS Reals
VARIABLE x
Init == x = 0
Next == x' = x
THEOREM Said == ASSUME 1.5 = 1, NEW a \in {2.5} PROVE 3.5 = a
THEOREM Shown == TRUE
<1> DEFINE q == 1.5
<1>1. LET z == 2.5 IN z = q
  OBVIOUS
<1> QED BY 3.5 = 7 / 2
USE 4.5 = 9 / 2
====

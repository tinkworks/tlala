------------------------------- MODULE Later -------------------------------
\* Modules further down in the same file, which TLC reads since 1.8: they are found where no file has their name.
EXTENDS LaterMiddle, TLC
VARIABLE x
Low == INSTANCE LaterLast WITH y <- x
Init == x = 0
Next == x' = (x + step) % Size
Below == x < 3
Other == Low!Even
=============================================================================
This is no TLA+, and neither is a line like  ---- MODULE LaterLast ----  with more around it.

--------------------------- MODULE LaterLast ---------------------------
EXTENDS Naturals
VARIABLE y
Even == y % 2 = 0
=============================================================================

----MODULE LaterMiddle----
EXTENDS Naturals
CONSTANT Size
step == 2
=============================================================================

---- MODULE LaterMiddle ----
\* The first counts.
step == 1
====

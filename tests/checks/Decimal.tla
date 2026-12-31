---- MODULE Decimal ----
\* TLC refuses a spec with a decimal number, where nothing uses it too.
EXTENDS Reals
VARIABLE x
Init == x = 0
Next == x' = x
Unused == IF TRUE THEN 1 ELSE 1.5
====

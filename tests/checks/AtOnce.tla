---- MODULE AtOnce ----
\* A property with nothing temporal in it is asked of the initial states.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
One == x = 1
Zero == x = 0
And == One /\ [](x < 2)
InLet == LET one == 1 IN x = one
InLetZero == LET one == 1 IN x < one
====

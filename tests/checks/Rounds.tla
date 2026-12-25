---- MODULE Rounds ----
\* Definitions that use both a recursive operator and an instance with names around it: a parameter, a bound
\* name or a definition of the same `LET`. Finding what they read has to end.
EXTENDS Naturals
VARIABLE x
I(k) == INSTANCE Below
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 1
Next == x < 4 /\ x' = x + 1
Under(k) == x < Sum(3) /\ I(k)!Under
Good == Under(9)
Few == Under(3)
Kept == x < Sum(3) /\ LET m == Sum(2)
                          J == INSTANCE Below WITH k <- m + 2
                      IN J!Under
KeptAll == Kept
Bound == x < Sum(3) /\ \A i \in 3..4 : LET J == INSTANCE Below WITH k <- i
                                           K(k) == INSTANCE Below
                                       IN J!Under /\ K(i)!Under
BoundAll == Bound
count[n \in 0..4] ==
    LET J == INSTANCE Below WITH k <- n
    IN IF n = 0 THEN 0 ELSE (IF J!Under THEN 1 ELSE 0) + count[n - 1]
Counted == count[Sum(2) + 1] = 4 - x
CountedAll == Counted
CountedFew == count[Sum(2) + 1] > 1
CountedFewAll == CountedFew
\* tlala refuses this one: tests/check.rs holds it to that.
Own == I(9)!UnderDown
OwnAll == Own
====

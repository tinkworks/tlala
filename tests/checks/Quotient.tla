---- MODULE Quotient ----
\* TLC has no real numbers: its module `Reals` has those of `Integers`, and three definitions that have no use unless the
\* config says what `Real` or `Infinity` is, which then counts inside the module too.
EXTENDS Reals, FiniteSets
VARIABLE x
Init == x = 4
Next == x > 1 /\ x' = x - 1
Halve == x > 1 /\ x' = x / 2
Few == 0..4
Large == 1000
Low == x < 4
Typed == x \in Real
Bounded == x < Infinity
Unused(a) == a / 2 + Infinity
Text == Real = "Reals" /\ -x \in Int /\ x \in Nat
\* The order of strings is that in which TLC meets them.
Order == (CHOOSE s \in {"r", "Infinity", "Real", "m", "i", "Reals"} : s # "Real") = "Reals"
Later == (CHOOSE s \in {"r", "i", "Infinity"} : TRUE) = "Infinity"
====

---- MODULE Recursion ----
\* Recursive operators and functions, CASE, CHOOSE, and several initial states.
EXTENDS Integers, Sequences, FiniteSets
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE IN x + Sum(S \ {x})
RECURSIVE Even(_), Odd(_)
Even(n) == n = 0 \/ Odd(n - 1)
Odd(n) == n # 0 /\ Even(n - 1)
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
VARIABLES s, out
Init == s \in SUBSET (1..4) /\ out \in {"none"}
Next == \E x \in s : /\ s' = s \ {x}
                     /\ out' = CASE Even(x) -> "even" [] Odd(x) -> "odd"
Done == s = {} /\ UNCHANGED <<s, out>>
Step == Next \/ Done
SumOK == Sum(s) \in 0..10 /\ fact[Cardinality(s)] <= 24
NotTen == Sum(s) # 10
OnlyOdd == out # "even"
====

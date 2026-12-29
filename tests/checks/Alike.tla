---- MODULE Alike ----
(* Conditions that use one definition twice, or two parts that are nearly the same: src/inputs.rs has
   the first share what they remember, and keeps the others apart. *)
EXTENDS Integers
VARIABLES x, y

Init == x \in 0..3 /\ y \in 0..3
Next == x' = (x + 1) % 4 /\ y' = (y + x) % 4

Far(a, b) == \E i \in 1..3 : \A j \in 1..4 : i + a < j * b
Each(P(_, _)) == \A p \in 0..x, q \in 0..y : P(p, q)

Twice == Each(LAMBDA p, q : Far(p, q) \/ ~Far(p, q))
Swapped == Each(LAMBDA p, q : Far(p, q) => p = q \/ ~Far(q, p))
Same == Each(LAMBDA p, q : Far(p, q) => q > 1 \/ ~Far(p, p))
Number == Each(LAMBDA p, q : Far(p, q) => \E i \in 1..3 : \A j \in 1..5 : i + p < j * q)
Operator == Each(LAMBDA p, q : Far(p, q) \/ \E i \in 1..3 : \A j \in 1..4 : i + p >= j * q)
Bound == Each(LAMBDA p, q : Far(p, q) \/ ~\E i \in 1..3 : \A j \in 1..4 : j + p < i * q)
Free == Each(LAMBDA p, q : Far(p, q) = \E i \in 1..3 : \A j \in 1..4 : p + i < j * q)

(* The names of one loop are told from each other, and so are two ENABLED. *)
One(p) == [i, j \in 1..3 |-> i * p - j]
Two(p) == [i, j \in 1..3 |-> j * p - i]
Pair == \A p \in 1..x : One(p)[1, 2] = p - 2 /\ Two(p)[1, 2] = 2 * p - 1
Low(p) == x' \in 0..3 /\ x' < p - 1 /\ \A i, j \in 1..2 : x' < i + j + p
High(p) == x' \in 0..3 /\ x' > p /\ \A i, j \in 1..2 : x' < i + j + p
Can == \A p \in 0..x : (ENABLED Low(p)) = (p > 1) /\ (ENABLED High(p)) = (p < 3)
====

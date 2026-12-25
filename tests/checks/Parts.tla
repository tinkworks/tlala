---- MODULE Parts ----
\* Sets that are too large to write out, asked in state after state: what is in them is asked anew each time.
EXTENDS Integers, Sequences
CONSTANT Null
VARIABLE x
Some == Int \cup {Null}
Low == {n \in Int : n < 3}
Slots == UNION {[0..1 -> Some]}
Lows == [a : [{1} -> Low], b : SUBSET {1, 2}]
Init == x = 0
Next == x < 4 /\ x' = x + 1
Function == [i \in 0..1 |-> IF x = 3 THEN "s" ELSE x] \in [0..1 -> Low]
Record == [a |-> <<x>>, b |-> {1}] \in Lows
Subset == [a |-> <<0>>, b |-> {x}] \in [a : [{1} -> Low], b : SUBSET {0, 1, 2}]
Subsets == {x, 0} \in SUBSET Low
Sequence == <<x, 1>> \in Seq(Low)
Product == <<1, x>> \in {1, 2} \X Low
Domain == [i \in 0..x |-> 1] \in [0..2 -> Low] \/ x # 3
Union == [i \in 0..1 |-> IF x = 3 THEN Null ELSE x] \in Slots
UnionTo == [i \in 0..(IF x = 3 THEN 2 ELSE 1) |-> x] \in Slots
Moving == [i \in 0..1 |-> x] \in [0..1 -> {n \in Int : n <= x}]
MovingTo == [i \in 0..1 |-> x] \in [0..1 -> {n \in Int : n < 2 * x + 1 /\ x # 3}]
====

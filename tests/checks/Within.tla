---- MODULE Within ----
EXTENDS Naturals
\* Every part of a set is worked out, also where one of them already says what is in it.
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Cup == x \in ((x..9) \cup {1 \div x})
Minus == ~((x + 5) \in ({1} \ {1 \div x}))
Cap == ~((x + 5) \in ({1} \cap {1 \div x}))
Filter == 1 \in {y \in x..3 : 6 \div (3 - y) > 0}
Some == \E v \in {y \in x..3 : 6 \div (3 - y) > 0} : v = x
Each == ~(\A v \in {y \in x..3 : 6 \div (3 - y) > 0} : v > x)
Chosen == (CHOOSE v \in {y \in x..3 : 6 \div (3 - y) > 0} : TRUE) = x
Union == x \in UNION {{x}, {1 \div x}}
Subset == {x} \in SUBSET ((x..3) \cup {1 \div x})
Funs == [i \in {1} |-> x] \in [{1} -> {x} \cup {1 \div x}]
Recs == [a |-> x] \in [a : {x} \cup {1 \div x}]
Endless == x \in (Nat \cup {1 \div x})
Nothing == ~(x \in ({y \in Nat : TRUE} \cup {1 \div x}))
Listed == x + 1 \in (Nat \cup {"a"})
Mixed == x \in ({0} \cup {2, "a"})
Named == "n" \in (Nat \cup {"n"})
Lazy == x \in ((x..9) \cup {n \in Nat : n > x})
====

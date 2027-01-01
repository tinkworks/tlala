---- MODULE LetShared ----
\* A nested module and the one around it have one constant, and a WITH gives it a name that is bound around the instance.
\* What the nested one reads around it and isn't copied in, as it uses itself or is long, has that name's value too.
EXTENDS ScopeConsts, Naturals
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN c ELSE c + Sum(n - 1)
RECURSIVE Set(_)
Set(n) == IF n = 0 THEN {} ELSE {c + j : j \in 1..n} \cup Set(n - 1)
Long(n) == c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n + c*n
---- MODULE Leaf ----
EXTENDS ScopeConsts
Sums == Sum(2)
Sets == Set(2)
Longs == Long(2)
====
J == INSTANCE Leaf
P(z) == INSTANCE Leaf WITH c <- z
Init == x = 2
Next == UNCHANGED x
Given == [i \in 1..2 |-> P(i)!Sums] = <<3, 6>>
InLet == \A i \in {10} : (LET I == INSTANCE Leaf WITH c <- i IN <<I!Sums, I!Sets, I!Longs>>) = <<30, {11, 12}, 400>>
Own == <<J!Sums, J!Sets, J!Longs>> = <<3, {2, 3}, 40>>
NotOwn == x # 2 \/ \E i \in {10} : (LET I == INSTANCE Leaf WITH c <- i IN I!Sets) = J!Sets
====

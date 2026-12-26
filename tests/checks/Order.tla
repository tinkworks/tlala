---- MODULE Order ----
\* A step that breaks an invariant and an action property: TLC looks at the state first.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Early == x < 3
Two == [][x' < 3]_x
One == [][x' < 2]_x
Fails == [][x' < 3 \/ x' \in {"a"}]_x
Branches == \/ x < 3 /\ x' = x + 1
            \/ x = 2 /\ x' = 7
Jump == [][x' # 7]_x
Below == x # 3
\* A constraint that can't be worked out where `Early` breaks: TLC asks it first.
Can == x < 3 \/ x \in {"a"}
May == x' < 3 \/ x' \in {"a"}
====

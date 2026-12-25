---- MODULE Reading ----
\* Sets that can't be listed, one inside the other, that read the variable: none can be kept from one state to the next.
EXTENDS Integers
VARIABLE x
R0 == {k \in Nat : k > x}
R1 == (R0 \cap {k \in Int : k /= x + 91}) \ {x + 51}
R2 == (R1 \cap {k \in Int : k /= x + 92}) \ {x + 52}
R3 == (R2 \cap {k \in Int : k /= x + 93}) \ {x + 53}
R4 == (R3 \cap {k \in Int : k /= x + 94}) \ {x + 54}
R5 == (R4 \cap {k \in Int : k /= x + 95}) \ {x + 55}
R6 == (R5 \cap {k \in Int : k /= x + 96}) \ {x + 56}
R7 == (R6 \cap {k \in Int : k /= x + 97}) \ {x + 57}
R8 == (R7 \cap {k \in Int : k /= x + 98}) \ {x + 58}
R9 == (R8 \cap {k \in Int : k /= x + 99}) \ {x + 59}
R10 == (R9 \cap {k \in Int : k /= x + 100}) \ {x + 60}
R11 == (R10 \cap {k \in Int : k /= x + 101}) \ {x + 61}
R12 == (R11 \cap {k \in Int : k /= x + 102}) \ {x + 62}
R13 == (R12 \cap {k \in Int : k /= x + 103}) \ {x + 63}
R14 == (R13 \cap {k \in Int : k /= x + 104}) \ {x + 64}
R15 == (R14 \cap {k \in Int : k /= x + 105}) \ {x + 65}
R16 == (R15 \cap {k \in Int : k /= x + 106}) \ {x + 66}
Init == x = 0
Next == x < 5 /\ x' = x + 1
In == x + 1 \in R16 /\ x \notin R16 /\ x + 90 + 16 \notin R16
Few == x + 90 + x \in R16
====

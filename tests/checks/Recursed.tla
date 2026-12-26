---- MODULE Recursed ----
\* The config has something else in place of what uses itself: in its own body an operator is that, and a function isn't.
EXTENDS RecursedIn
VARIABLE x
Seven(n) == 7
Nine(T(_), n) == 9
Id(a) == a
eight == [n \in 0..3 |-> 8]
I(d) == INSTANCE RecursedIn WITH c <- d
J == INSTANCE RecursedIn WITH c <- 5
Init == x = 0
Next == x' = 1 - x
InLet(Of(_)) == LET K == INSTANCE RecursedIn WITH c <- 5 IN Of(<<K!Down(1), K!Down(0), K!f[1], K!f[0]>>)
Is(v) == v = <<7, 5, 5, 5>>
Operators == /\ I(5)!Down(1) = 7 /\ I(x)!Down(0) = x /\ J!Down(1) = 7 /\ J!Down(0) = 5
             /\ I(5)!Uses(1) = 7 /\ J!Uses(1) = 7 /\ Down(1) = 7
             /\ I(5)!Last(Id, 1) = 9 /\ J!Last(Id, 1) = 9 /\ I(x)!Last(Id, 0) = x /\ Last(Id, 0) = 9
Functions == /\ I(5)!f[1] = 5 /\ I(x)!f[0] = x /\ J!f[1] = 5 /\ J!f[0] = 5
             /\ I(5)!Usesf(1) = 8 /\ J!Usesf(1) = 8 /\ f[1] = 8
Both == InLet(Is)
OperatorsFew == I(x)!Down(1) = 7 /\ I(x)!Down(0) = 0
FunctionsFew == I(x)!f[1] = 0
Same(a) == LET RECURSIVE F(_)
               F(n) == IF n = 0 THEN a ELSE F(n - 1)
           IN  F(2)
Next2 == [][I(x)!Down(1)' = 7 /\ I(x)!f[1]' = x' /\ Same(x)' = x']_x
Moves == [][LET RECURSIVE F(_)
                F(n) == IF n = 0 THEN x' ELSE F(n - 1) + 1
            IN  F(x) = x' + x]_x
====

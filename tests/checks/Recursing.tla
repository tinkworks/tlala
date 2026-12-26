---- MODULE Recursing ----
\* What uses itself in a LET, or in an instance with arguments: in properties, with primes, primed and in an `ENABLED`.
EXTENDS Naturals
VARIABLES x, y
I(c) == INSTANCE RecursingIn
Init == x = 0 /\ y = 0
\* Its body reads what the step gives `x`.
Next == /\ x' = (x + 1) % 4
        /\ LET sum[n \in 0..2] == IF n = 0 THEN x' ELSE sum[n - 1] + n IN y' = sum[2] % 4
Sums == y = (x + 3) % 4
SumsOrFirst == Sums \/ x = 0
Reaches == LET top[n \in 0..3] == IF n = 0 THEN 0 ELSE top[n - 1] + 1 IN []<>(x = top[3])
Returns == \A k \in 0..1 : LET RECURSIVE Up(_)
                               Up(n) == IF n = 0 THEN k ELSE Up(n - 1) + 1
                           IN  (x = Up(1)) ~> (x = Up(2))
Stays == LET top[n \in 0..3] == IF n = 0 THEN 0 ELSE top[n - 1] + 1 IN <>[](x < top[3])
Below == LET top[n \in 0..3] == IF n = 0 THEN 0 ELSE top[n - 1] + 1 IN [](x < top[3])
Fair == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Twice(a) == LET f[n \in 0..2] == IF n = 0 THEN a ELSE f[n - 1] + a
                RECURSIVE F(_)
                F(n) == IF n = 0 THEN f[1] ELSE F(n - 1)
            IN  F(2)
Primed == [][Twice(x)' = 2 * x' /\ (LET f[n \in 0..2] == IF n = 0 THEN x ELSE f[n - 1] IN f[2]' - f[2]) = x' - x]_x
PrimedFew == [][Twice(x)' < 6]_x
Can == ENABLED (/\ x' \in 0..5
                /\ LET f[n \in 0..2] == IF n = 0 THEN x' ELSE f[n - 1] IN f[2] = x + 2
                /\ y' = Twice(x)')
CanFour == ENABLED (/\ x' \in 0..3
                    /\ LET f[n \in 0..2] == IF n = 0 THEN x' ELSE f[n - 1] IN f[2] = x + 1
                    /\ y' = 0)
Within == /\ I(x + 1)!f[2] = x + 1
          /\ I(x)!Down(2) = x
          /\ \A k \in 0..2 : I(k + x)!Both = <<k + x, k + x>>
WithinFew == I(x + 1)!Down(1) < 4
WithinStep == [][I(x + 1)!f[1]' = I(x' + 1)!f[2]]_x
\* Worked out at each use, the innermost argument would be needed 4^16 times.
Nested == I(I(I(I(I(I(I(I(I(I(I(I(I(I(I(I(x + 1)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four)!Four = (x + 1) % 5
NestedFew == I(I(x + 1)!Four)!Four < 3
Next1 == I(x' + 1)!Four = (I(x)!Four + 3) % 5 /\ I(x + 1)!f[1]' = x' + 1
NestedStep == [][Next1 \/ x' = 0]_x
====

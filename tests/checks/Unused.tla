---- MODULE Unused ----
\* Primes that a formula has and doesn't use, tests with a prime around them, and an instance's variable that
\* stands for a constant.
EXTENDS Naturals, Sequences
VARIABLE x
First(a, b) == a
Init == x = 0
Next == x = 0 /\ x' = 1
Always0 == [](First(x, x') = 0)
Let0 == [](LET next == x' IN x = 0)
Select == [][LET Is(e) == e = x IN SelectSeq(<<0, 1>>, Is)' = <<x>>]_x
Selected == [][LET Is(e) == e = x IN SelectSeq(<<0, 1>>, Is)' = <<x'>>]_x
M == INSTANCE UnusedIn WITH v <- 3
Can == M!Can
====

---- MODULE Timed ----
\* A `VIEW` with the level tells apart the same state at each level, as a spec that follows a log line by line needs.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
View == <<x, TLCGet("level")>>
Until == TLCGet("level") < 4
\* The distinct states, those generated and the levels.
Is(d, g, l) == LET s == TLCGet("stats") IN <<s.distinct, s.generated, s.diameter>> = <<d, g, l>>
Steps == Is(4, 5, 4)
States == Is(3, 4, 3)
Two == Is(2, 3, 2)
====

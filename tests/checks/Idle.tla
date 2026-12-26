---- MODULE Idle ----
\* Steps that change no variable, and that an invariant fails after: it reads the level, which is another.
EXTENDS Naturals, TLC
VARIABLE x
Lev == TLCGet("level")
Init == x = 0
Same == x' = x
Seen == <<x, Lev>>
Short == Lev < 5
Once == Lev < 1
Next == x' = x \/ (x < 3 /\ x' = x + 1)
Low == Lev < 4
====

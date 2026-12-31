---- MODULE Middle ----
\* `\cdot` wherever a step is: with more around it, with values from around it, in what uses itself, as a condition and in an
\* ENABLED. A name stands for what it says where it is used: in the second action, of the state in the middle.
EXTENDS Integers, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Add(n) == x' = (x + n) % 8 /\ y' = y
Turn == \/ x' = (x + 1) % 4 /\ y' = y
        \/ x' = (x + 2) % 4 /\ y' = 1 - y
Two == Turn \cdot Turn
After == Two /\ x' # 3
Before == y' = 0 /\ Two
Both == x' \in 0..3 /\ y' \in 0..1 /\ Two
Not == Turn /\ ~Two
\* The state in the middle says nothing of `y`, and the second doesn't ask.
Little == (x' = 1) \cdot (x' = x + 1 /\ y' = 0)
Asks == (x' = 1) \cdot Turn
Let == LET d == (3 * x + 1) % 8 IN d # 6 /\ (Add(1) \cdot (x' = d /\ y' = d % 2))
To(n) == Add(1) \cdot (x' = n /\ y' = y)
Given == To((3 * x + 1) % 8)
Function == LET f[i \in 0..2] == IF i = 0 THEN x ELSE (f[i - 1] + 3) % 8 IN f[1] # 6 /\ (Add(1) \cdot (x' = f[2] /\ y' = y))
RECURSIVE Times(_)
Times(k) == IF k = 0 THEN Add(1) ELSE Times(k - 1) \cdot Add(k)
RECURSIVE Then(_, _)
Then(k, n) == IF k = 0 THEN x' = n /\ y' = y ELSE Add(1) \cdot Then(k - 1, (n + x) % 8)
Again == x < 7 /\ Then(2, x)
Timed == Times(3)
Local == LET RECURSIVE Go(_) Go(k) == IF k = 0 THEN Turn ELSE Turn \cdot Go(k - 1) IN Go(2)
Do(Op(_), n) == Op(n) \cdot Op(n + 1)
Operators == LET d == x + 1 IN Do(LAMBDA n : x' = (d + n) % 8 /\ y' = y, 1)
\* The state in the middle is one step on.
Level == x < 6 /\ (Add(1) \cdot (TLCGet("level") = 2 /\ Add(1)))
Levels == x < 6 /\ (Add(1) \cdot (Add(1) \cdot (TLCGet("level") = 3 /\ Add(1))))
I == INSTANCE MiddleIn WITH v <- x, w <- y
Swapped == INSTANCE MiddleIn WITH v <- y, w <- x
Inside == I!Both \/ I!To(x + y)
Turned == Swapped!Both
Can == ENABLED (Turn \cdot (x = 2 /\ Turn))
CanNot == ENABLED (Turn \cdot (x > 3 /\ Turn))
CanIn == ENABLED I!Both
IsTwo == [][Two]_vars
IsOne == [][Turn \cdot UNCHANGED vars]_vars
IsNot == ~Two
Fair == Init /\ [][Two]_vars /\ WF_vars(Two /\ x' = 2)
Comes == []<>(x = 2)
Goes == []<>(x = 1)
====

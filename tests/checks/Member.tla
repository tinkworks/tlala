---- MODULE Member ----
\* `I!Op` where the config replaces `Op`: as it is written, unless a line names a module.
EXTENDS MemberIn
More(n) == n < 3
Less(n) == n < 1
Three == 3
Wrapped(n) == LET J == INSTANCE MemberIn IN J!May(n) \/ n = 2
I == INSTANCE MemberIn
P(y) == INSTANCE MemberIn WITH x <- y
M == INSTANCE MemberMid
Init == x = 0
Next == May(x) /\ x' = x + 1
Few == x < 3
Named == x = 2 => ~I!May(x)
Inside == x = 2 => ~I!Through(x)
Within == x = 2 => LET J == INSTANCE MemberIn IN ~J!May(x)
Given == x = 2 => ~P(x)!May(x)
Copied == x = 2 => ~M!May(x)
CopiedInside == x = 2 => ~M!Again(x)
Plain == x < I!Two
====

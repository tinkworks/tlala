---- MODULE ScopeIdle ----
\* What reads no constant that an instance has something else for is not refused for one it only stands near.
EXTENDS ScopeIdleParts
VARIABLE x
Y == INSTANCE ScopeIdleOne WITH k <- 5
Z == INSTANCE ScopeIdleTwo WITH k <- 5
Init == x = 2
Next == UNCHANGED x
Kept == <<Y!E, Z!G, Own>> = <<1, 7, 1>>
NotKept == x # 2 \/ ~Kept
====

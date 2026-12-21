---- MODULE InstanceSymbolBeforeDefinition ----
\* A prefix symbol put in last by `WITH` stands alone when a definition follows it.
INSTANCE M WITH x <- -
Y1 == 1
INSTANCE M WITH x <- ~
Y2(a) == 1
INSTANCE M WITH x <- []
a ++ b == 1
INSTANCE M WITH x <- <>
f[a \in 1..2] == 1
INSTANCE M WITH x <- SUBSET
Y3 == 1
INSTANCE M WITH x <- UNION
Y4 == 1
INSTANCE M WITH x <- DOMAIN
Y5 == 1
INSTANCE M WITH x <- ENABLED
Y6 == 1
INSTANCE M WITH x <- UNCHANGED
Y7 == 1
INSTANCE M WITH x <- /\
Y8 == 1
INSTANCE M WITH x <- \/
Y9 == 1
INSTANCE M WITH x <- -.
Y10 == 1
I1 == INSTANCE M WITH x <- -, z <- ~
Y11 == 1
I2 == INSTANCE M WITH x <- [] Y12 == 1
INSTANCE M WITH x <- ~ ~
Y13 == 1
INSTANCE M WITH x <- -
Y14
====

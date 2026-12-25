---- MODULE InstanceSymbolBeforeProof ----
\* `\X` put in last by `WITH`, where SANY reads it as an expression, and symbols it reads so everywhere.
Y == 1
INSTANCE M WITH x <- \X
USE Y
INSTANCE M WITH x <- \times
HIDE Y
INSTANCE M WITH x <- \X
LEMMA TRUE
INSTANCE M WITH x <- +
PROPOSITION TRUE
INSTANCE M WITH x <- -.
COROLLARY TRUE
X == LET I == INSTANCE M WITH x <- \X IN \X({1}, {2})
THEOREM TRUE
<1>1. INSTANCE M WITH x <- \X
<1>2. INSTANCE M WITH x <- +
<1> QED
====

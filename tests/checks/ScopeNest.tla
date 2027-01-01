---- MODULE ScopeNest ----
\* tinkworks/tlala#217: a random nest, with unnamed instances of modules that others extend.
EXTENDS ScopeNestV0, TLC, Sequences
VARIABLE v
INSTANCE ScopeNestV1 WITH c1 <- 104
---- MODULE M1 ----
EXTENDS ScopeNestV0, ScopeNestV1
Nc == <<105, D0>>
Nb == <<106, x0>>
---- MODULE M2 ----
EXTENDS ScopeNestV0
Na == <<107, D0>>
W3 == <<D0, D1, Na, Nb, Nc, c1, x0, N0!R0, N1!R1>>
====
---- MODULE M4 ----
EXTENDS ScopeNestV0, M2, ScopeNestL1
---- MODULE M5 ----
EXTENDS ScopeNestL1, ScopeNestV1
Nd == <<108, D1>>
W6 == <<D0, D1, Na, Nb, Nc, Nd, Ne, W3, c1, x0, N0!R0, N1!R1>>
====
Nd == <<109, W3>>
I2 == INSTANCE M2 WITH x0 <- 110
I1 == INSTANCE M2 WITH x0 <- 111
W9 == <<D0, D1, Na, Nb, Nc, Nd, Ne, W3, c1, x0, N0!R0, N1!R1, I2!W3, I1!W3>>
====
I0 == INSTANCE M2
I2 == INSTANCE M4 WITH x0 <- 112
W12 == <<D0, D1, Nb, Nc, c1, x0, N0!R0, N1!R1, I0!W3, I2!W9>>
====
Na == 113
I2 == INSTANCE M1 WITH c1 <- 114
W14 == <<D0, D1, Na, x0, N0!R0, N1!R1, I2!W12>>
Init == x0 = 1 /\ v = W14
Next == UNCHANGED <<v, x0>>
Kept == v = <<<<1, 0>>, <<104, 0>>, 113, 1, <<1, 1>>, <<104, 1>>, <<<<1, 0>>, <<114, 0>>, <<106, 1>>, <<105, <<1, 0>>>>, 114, 1, <<1, 1>>, <<114, 1>>, <<<<1, 0>>, <<114, 0>>, <<107, <<1, 0>>>>, <<106, 1>>, <<105, <<1, 0>>>>, 114, 1, <<1, 1>>, <<114, 1>>>>, <<<<112, 0>>, <<114, 0>>, <<107, <<112, 0>>>>, <<106, 112>>, 102, <<109, <<<<112, 0>>, <<114, 0>>, <<107, <<112, 0>>>>, <<106, 112>>, <<105, <<112, 0>>>>, 114, 112, <<112, 1>>, <<114, 1>>>>>>, 103, <<<<112, 0>>, <<114, 0>>, <<107, <<112, 0>>>>, <<106, 112>>, <<105, <<112, 0>>>>, 114, 112, <<112, 1>>, <<114, 1>>>>, 114, 112, <<112, 1>>, <<114, 1>>, <<<<110, 0>>, <<114, 0>>, <<107, <<110, 0>>>>, <<106, 110>>, <<105, <<110, 0>>>>, 114, 110, <<110, 1>>, <<114, 1>>>>, <<<<111, 0>>, <<114, 0>>, <<107, <<111, 0>>>>, <<106, 111>>, <<105, <<111, 0>>>>, 114, 111, <<111, 1>>, <<114, 1>>>>>>>>>>
====

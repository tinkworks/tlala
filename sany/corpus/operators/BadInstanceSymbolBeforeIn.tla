---- MODULE BadInstanceSymbolBeforeIn ----
X == LET I == INSTANCE M WITH a <- - IN 1
====

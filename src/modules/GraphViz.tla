---- MODULE GraphViz ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else, and that this is an error.
EXTENDS TLC

DotDiGraph(G, VL(_), EL(_)) == TRUE
-----------------------------------------------------------------------------
DotDiGraphCode(G, VL(_), EL(_)) == Assert(FALSE, "DotDiGraph is worked out by code of TLC's own: that can't be checked yet")
====

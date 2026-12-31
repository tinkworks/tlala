---- MODULE Statistics ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else. The code is in src/drawn.rs.
EXTENDS TLC

ChiSquare(expected, actual, alpha) == TRUE
-----------------------------------------------------------------------------
ChiSquareCode(expected, actual, alpha) == ChiSquare(expected, actual, alpha)
====

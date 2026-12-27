---- MODULE Statistics ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else, and that this is an error.
EXTENDS TLC

ChiSquare(expected, actual, alpha) == TRUE
-----------------------------------------------------------------------------
ChiSquareCode(expected, actual, alpha) == Assert(FALSE, "ChiSquare is worked out by code of TLC's own: that can't be checked yet")
====

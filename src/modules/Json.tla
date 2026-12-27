---- MODULE Json ----
\* As in Graphs.tla: what TLC has code of its own for, and after the line what tlala has. What reads or writes a file or runs
\* a program isn't done, and that is an error: the definition alone would say that it was.
EXTENDS TLC

JsonSerialize(absoluteFilename, value) == TRUE
JsonDeserialize(absoluteFilename) == CHOOSE val : TRUE
ndJsonSerialize(absoluteFilename, value) == TRUE
ndJsonDeserialize(absoluteFilename) == CHOOSE val : TRUE
-----------------------------------------------------------------------------
JsonSerializeCode(absoluteFilename, value) == Assert(FALSE, "JsonSerialize reads or writes a file: that can't be checked yet")
JsonDeserializeCode(absoluteFilename) == Assert(FALSE, "JsonDeserialize reads or writes a file: that can't be checked yet")
ndJsonSerializeCode(absoluteFilename, value) == Assert(FALSE, "ndJsonSerialize reads or writes a file: that can't be checked yet")
ndJsonDeserializeCode(absoluteFilename) == Assert(FALSE, "ndJsonDeserialize reads or writes a file: that can't be checked yet")
====

---- MODULE Json ----
\* As in Graphs.tla: what TLC has code of its own for, and after the line what tlala has. What reads or writes a file or runs
\* a program isn't done, and that is an error: the definition alone would say that it was.
EXTENDS TLC

\* The names in these three are LOCAL there. Java writes other text than what these say.
ToJsonString(F, D) == TRUE
ToJsonArrayString(F, D) == TRUE
ToJsonObjectString(F, D) == TRUE
ToJson(value) == IF DOMAIN value = {} THEN "{}" ELSE ToJsonString(value, DOMAIN value)
ToJsonArray(value) == IF DOMAIN value = {} THEN "[]" ELSE ToJsonArrayString(value, DOMAIN value)
ToJsonObject(value) == IF DOMAIN value = {} THEN "{}" ELSE ToJsonObjectString(value, DOMAIN value)
JsonSerialize(absoluteFilename, value) == TRUE
JsonDeserialize(absoluteFilename) == CHOOSE val : TRUE
ndJsonSerialize(absoluteFilename, value) == TRUE
ndJsonDeserialize(absoluteFilename) == CHOOSE val : TRUE
-----------------------------------------------------------------------------
ToJsonCode(value) == Assert(FALSE, "ToJson is worked out by code of TLC's own: that can't be checked yet")
ToJsonArrayCode(value) == Assert(FALSE, "ToJsonArray is worked out by code of TLC's own: that can't be checked yet")
ToJsonObjectCode(value) == Assert(FALSE, "ToJsonObject is worked out by code of TLC's own: that can't be checked yet")
JsonSerializeCode(absoluteFilename, value) == Assert(FALSE, "JsonSerialize reads or writes a file: that can't be checked yet")
JsonDeserializeCode(absoluteFilename) == Assert(FALSE, "JsonDeserialize reads or writes a file: that can't be checked yet")
ndJsonSerializeCode(absoluteFilename, value) == Assert(FALSE, "ndJsonSerialize reads or writes a file: that can't be checked yet")
ndJsonDeserializeCode(absoluteFilename) == Assert(FALSE, "ndJsonDeserialize reads or writes a file: that can't be checked yet")
====

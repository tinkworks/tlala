---- MODULE Json ----
\* As in Graphs.tla: what TLC has code of its own for. The code for what is after the line is in src/json.rs and src/files.rs.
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
ToJsonCode(value) == ToJson(value)
ToJsonArrayCode(value) == ToJsonArray(value)
ToJsonObjectCode(value) == ToJsonObject(value)
JsonSerializeCode(absoluteFilename, value) == JsonSerialize(absoluteFilename, value)
JsonDeserializeCode(absoluteFilename) == JsonDeserialize(absoluteFilename)
ndJsonSerializeCode(absoluteFilename, value) == ndJsonSerialize(absoluteFilename, value)
ndJsonDeserializeCode(absoluteFilename) == ndJsonDeserialize(absoluteFilename)
====

---- MODULE Json ----
\* What tlala has code for in this one of the CommunityModules, with the same text as there.
LOCAL INSTANCE TLC
\* Those that the next three name are never worked out.
LOCAL ToJsonString(F, D) == ""
LOCAL ToJsonArrayString(F, D) == ""
LOCAL ToJsonObjectString(F, D) == ""

ToJson(value) ==
  IF DOMAIN value = {} THEN
    "{}"
  ELSE
    ToJsonString(value, DOMAIN value)

ToJsonArray(value) ==
  IF DOMAIN value = {} THEN
    "[]"
  ELSE
    ToJsonArrayString(value, DOMAIN value)

ToJsonObject(value) ==
  IF DOMAIN value = {} THEN
    "{}"
  ELSE
    ToJsonObjectString(value, DOMAIN value)

JsonSerialize(absoluteFilename, value) ==
  TRUE

JsonDeserialize(absoluteFilename) ==
  CHOOSE val : TRUE

ndJsonSerialize(absoluteFilename, value) ==
  TRUE

ndJsonDeserialize(absoluteFilename) ==
  CHOOSE val : TRUE
====

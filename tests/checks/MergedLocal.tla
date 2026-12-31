---- MODULE MergedLocal ----
\* The names that others have of `I` are those that the `LOCAL` one doesn't have.
LOCAL I == INSTANCE MergedTwo
INSTANCE MergedHas
Within == <<I!Both, I!One, I!Two>>
====

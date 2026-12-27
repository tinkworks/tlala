---- MODULE SVG ----
\* What tlala has code for in this one of the CommunityModules, with the same text as there.
LOCAL INSTANCE Integers

PointOnLine(from, to, segment) ==
    [x |-> from.x + ((to.x - from.x) \div segment), 
     y |-> from.y + ((to.y - from.y) \div segment)]
====

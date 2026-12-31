---- MODULE SVG ----
\* What tlala has code for in this one of the CommunityModules, with the same text as there.
LOCAL INSTANCE Integers
SVGElemToString(elem) == 
    TRUE

NodeOfRingNetwork(cx, cy, r, n, m) ==
    [ x |-> 0, y |-> 0 ]

NodesOfDirectedMultiGraph(nodes, edges, options) ==
    CHOOSE f \in [ nodes -> [x: Int, y: Int] ]: TRUE

PointOnLine(from, to, segment) ==
    [x |-> from.x + ((to.x - from.x) \div segment), 
     y |-> from.y + ((to.y - from.y) \div segment)]
====

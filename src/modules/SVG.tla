---- MODULE SVG ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else, and that this is an error.
EXTENDS Integers, TLC

SVGElemToString(elem) == TRUE
NodeOfRingNetwork(cx, cy, r, n, m) == [x |-> 0, y |-> 0]
NodesOfDirectedMultiGraph(nodes, edges, options) == CHOOSE f \in [nodes -> [x: Int, y: Int]] : TRUE
-----------------------------------------------------------------------------
SVGElemToStringCode(elem) == Assert(FALSE, "SVGElemToString is worked out by code of TLC's own: that can't be checked yet")
NodeOfRingNetworkCode(cx, cy, r, n, m) == Assert(FALSE, "NodeOfRingNetwork is worked out by code of TLC's own: that can't be checked yet")
NodesOfDirectedMultiGraphCode(nodes, edges, options) == Assert(FALSE, "NodesOfDirectedMultiGraph is worked out by code of TLC's own: that can't be checked yet")
====

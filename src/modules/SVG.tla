---- MODULE SVG ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else, and that this is an error.
EXTENDS Integers, TLC

SVGElemToString(elem) == TRUE
NodeOfRingNetwork(cx, cy, r, n, m) == [x |-> 0, y |-> 0]
NodesOfDirectedMultiGraph(nodes, edges, options) == CHOOSE f \in [nodes -> [x: Int, y: Int]] : TRUE
PointOnLine(from, to, segment) ==
    [x |-> from.x + ((to.x - from.x) \div segment), 
     y |-> from.y + ((to.y - from.y) \div segment)]
-----------------------------------------------------------------------------
SVGElemToStringCode(elem) == Assert(FALSE, "SVGElemToString is worked out by code of TLC's own: that can't be checked yet")
NodeOfRingNetworkCode(cx, cy, r, n, m) == Assert(FALSE, "NodeOfRingNetwork is worked out by code of TLC's own: that can't be checked yet")
NodesOfDirectedMultiGraphCode(nodes, edges, options) == Assert(FALSE, "NodesOfDirectedMultiGraph is worked out by code of TLC's own: that can't be checked yet")

\* TLC's code cuts what `from + (to - from) / segment` is toward zero, where `\div` rounds down. It takes a `segment` below zero
\* too, and for 0 it has what Java makes an integer of infinity, or of no number.
PointOnLineCode(from, to, segment) ==
    LET s == IF segment < 0 THEN -segment ELSE segment
        On(a, b) ==
            LET d == IF segment < 0 THEN a - b ELSE b - a
                down == a + (d \div s)
            IN  CASE s # 0 -> IF down < 0 /\ d % s # 0 THEN down + 1 ELSE down
                  [] d > 0 -> 2147483647
                  [] d < 0 -> -2147483647 - 1
                  [] OTHER -> 0
    IN  [x |-> On(from.x, to.x), y |-> On(from.y, to.y)]
====

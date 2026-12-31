---- MODULE GraphViz ----
\* As in Json.tla: what TLC has code of its own for, whose text says something else.
EXTENDS Naturals, Sequences, FiniteSets, TLC

DotDiGraph(G, VL(_), EL(_)) == TRUE
-----------------------------------------------------------------------------
\* TLC names a node by a hash that it picks at random for each run. Here it is the node's place in the order of all of them.
RECURSIVE InOrder(_)
InOrder(S) == IF Cardinality(S) = 0 THEN <<>> ELSE LET first == CHOOSE x \in S : TRUE IN <<first>> \o InOrder(S \ {first})

RECURSIVE Joined(_)
Joined(texts) == IF texts = <<>> THEN "" ELSE Head(texts) \o Joined(Tail(texts))

DotDiGraphCode(G, VL(_), EL(_)) ==
    LET nodes == InOrder(G.node)
        edges == InOrder(G.edge)
        all == InOrder(G.node \cup {e[1] : e \in G.edge} \cup {e[2] : e \in G.edge})
        name == [n \in {all[i] : i \in DOMAIN all} |-> ToString(CHOOSE i \in DOMAIN all : all[i] = n)]
    IN  "digraph MyGraph {"
        \o Joined([i \in DOMAIN nodes |-> name[nodes[i]] \o "[label=" \o ToString(VL(nodes[i])) \o "];"])
        \o Joined([i \in DOMAIN edges |->
                      name[edges[i][1]] \o "->" \o name[edges[i][2]] \o "[label=" \o ToString(EL(edges[i])) \o "];"])
        \o "}"
====

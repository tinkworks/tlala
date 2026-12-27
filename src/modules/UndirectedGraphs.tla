---- MODULE UndirectedGraphs ----
\* What TLC has code of its own for in this one of the CommunityModules, as these definitions go through a set without end.
\* The module itself is read from its file. Where that defines the name and `Path` with the very text that is before the
\* line, tlala uses the definition after it that has the name with `Code` (src/modules.rs).
EXTENDS Naturals, Sequences, FiniteSets

Path(G) == {p \in Seq(G.node) :
             /\ p # << >>
             /\ \A i \in 1..(Len(p)-1) : {p[i], p[i+1]} \in G.edge}

AreConnectedIn(m, n, G) ==
  \E p \in Path(G) : (p[1] = m) /\ (p[Len(p)] = n)

SimplePath(G) ==
    { p \in Path(G) : \A i,j \in 1..Len(p) : p[i] = p[j] => i = j }

ConnectedComponents(G) ==
    LET IsCC(S) == /\ S # {}
                   /\ \A m,n \in S : \E p \in Seq(S) :
                         /\ p # << >>
                         /\ p[1] = m /\ p[Len(p)] = n
                         /\ \A i \in 1 .. Len(p)-1 : {p[i], p[i+1]} \in G.edge
    IN  { S \in SUBSET G.node :
            /\ IsCC(S)
            /\ \A T \in SUBSET G.node : S \subseteq T /\ S # T => ~ IsCC(T)
        }
-----------------------------------------------------------------------------
\* TLC asks this first of each graph.
IsFinite(G) == IsFiniteSet(G.node) /\ IsFiniteSet(G.edge)

\* The nodes with a path from `n`, which is a node.
From(n, G) ==
    LET More[found \in SUBSET G.node] ==
            LET new == {m \in G.node \ found : \E f \in found : {f, m} \in G.edge}
            IN  IF new = {} THEN found ELSE More[found \cup new]
    IN  More[{n}]

AreConnectedInCode(m, n, G) == CASE IsFinite(G) -> m \in G.node /\ n \in G.node /\ n \in From(m, G)

\* Those of each length, one node longer than those before.
SimplePathCode(G) ==
    LET Of[k \in 1..Cardinality(G.node)] ==
            IF k = 1 THEN {<<n>> : n \in G.node}
            ELSE UNION {{Append(p, m) : m \in {m \in G.node : /\ {p[Len(p)], m} \in G.edge
                                                             /\ \A i \in 1..Len(p) : p[i] # m}} : p \in Of[k - 1]}
    IN  CASE IsFinite(G) -> UNION {Of[k] : k \in 1..Cardinality(G.node)}

ConnectedComponentsCode(G) == CASE IsFinite(G) -> {From(n, G) : n \in G.node}
====

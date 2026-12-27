---- MODULE Paths ----
\* TLC has code for what the CommunityModules say of paths, whose definitions go through all sequences of nodes.
EXTENDS Naturals, Sequences, FiniteSets, TLC
D == INSTANCE Graphs
U == INSTANCE UndirectedGraphs
VARIABLES edges, n
N == 1..3
Pairs == {e \in SUBSET N : Cardinality(e) = 2}
\* A path of at most three nodes goes everywhere that one goes.
Short(P(_, _)) == {p \in UNION {[1..k -> N] : k \in 1..3} : \A i \in 1..Len(p) - 1 : P(p[i], p[i + 1])}
Simple(ps) == {p \in ps : \A i, j \in 1..Len(p) : p[i] = p[j] => i = j}
Joins(ps, a, b) == \E p \in ps : p[1] = a /\ p[Len(p)] = b
Directed ==
    LET G == [node |-> N, edge |-> edges]
        P(a, b) == <<a, b>> \in edges
        ps == Short(P)
    IN  /\ \A a, b \in N : D!AreConnectedIn(a, b, G) = Joins(ps, a, b)
        /\ D!SimplePath(G) = Simple(ps)
        /\ D!IsStronglyConnected(G) = \A a, b \in N : Joins(ps, a, b)
        /\ ~D!AreConnectedIn(1, 4, G) /\ ~D!AreConnectedIn(4, 4, G)
Undirected ==
    LET E == {{e[1], e[2]} : e \in edges}
        G == [node |-> N, edge |-> E]
        P(a, b) == {a, b} \in E
        ps == Short(P)
    IN  /\ \A a, b \in N : U!AreConnectedIn(a, b, G) = Joins(ps, a, b)
        /\ U!SimplePath(G) = Simple(ps)
        /\ U!ConnectedComponents(G) = {{b \in N : Joins(ps, a, b)} : a \in N}
        /\ U!IsStronglyConnected(G) = \A a, b \in N : Joins(ps, a, b)
Empty == [node |-> {}, edge |-> {}]
\* An edge to what is no node, or that is no pair, goes nowhere.
Odd == [node |-> N, edge |-> {<<1, 2, 3>>, <<1>>, <<2, 4>>, <<4, 3>>, <<2, 1>>}]
OddSets == [node |-> N, edge |-> {{}, N, {2, 4}, {4, 3}, {2}, {1, 2}}]
ASSUME /\ D!SimplePath(Empty) = {} /\ D!IsStronglyConnected(Empty) /\ ~D!AreConnectedIn(1, 1, Empty)
       /\ U!SimplePath(Empty) = {} /\ U!ConnectedComponents(Empty) = {} /\ ~U!IsStronglyConnected(Empty)
ASSUME /\ D!SimplePath(Odd) = {<<1>>, <<2>>, <<3>>, <<2, 1>>} /\ D!AreConnectedIn(2, 1, Odd) /\ ~D!AreConnectedIn(2, 3, Odd)
       /\ U!SimplePath(OddSets) = {<<1>>, <<2>>, <<3>>, <<1, 2>>, <<2, 1>>}
       /\ U!ConnectedComponents(OddSets) = {{1, 2}, {3}}
\* Every graph of three nodes, and a step that adds an edge.
Init == edges \in SUBSET (N \X N) /\ n = 0
Next == \E e \in N \X N : edges' = edges \cup {e} /\ n' = n
Grown == [node |-> N, edge |-> edges]
Connected == ~D!AreConnectedIn(1, 3, Grown)
\* The field has another name, which TLC finds though there is no node 5.
Typo == [node |-> N, edges |-> edges]
Missing == edges = {} \/ ~D!AreConnectedIn(5, 1, Typo)
MissingPath == edges = {} \/ D!SimplePath(Typo) # {}
MissingParts == edges = {} \/ U!ConnectedComponents([Typo EXCEPT !.node = {}]) = {}
Start == edges = {} /\ n = 0
Primed == [][D!AreConnectedIn(1, 3, Grown)' => <<1, 3>> \in edges']_edges
====

---- MODULE VectorClocks ----
\* As in Graphs.tla: what TLC has code of its own for, and after the line what tlala has.
EXTENDS Naturals, Sequences, FiniteSets, TLC

Range(f) == {f[x] : x \in DOMAIN f}
IsCausalOrder(log, clock(_)) == TRUE
CausalOrder(log, clock(_), node(_), domain(_)) ==
        CHOOSE newlog \in 
        { f \in 
            [ 1..Len(log) -> Range(log)] : 
                Range(f) = Range(log) } : 
                    IsCausalOrder(newlog, clock)
-----------------------------------------------------------------------------
\* A clock without a node has 0 for it.
Sum(c) ==
    LET Of[S \in SUBSET DOMAIN c] == IF S = {} THEN 0 ELSE LET n == CHOOSE n \in S : TRUE IN c[n] + Of[S \ {n}]
    IN  Of[DOMAIN c]
Known(c) == {<<n, c[n]>> : n \in {n \in DOMAIN c : c[n] # 0}}

\* What happened before has the smaller sum, and two clocks that aren't equal are in order or concurrent.
CausalOrderCode(log, clock(_), node(_), domain(_)) ==
    LET summed == [i \in 1..Len(log) |-> <<Sum(clock(log[i])), log[i]>>]
        sorted == SortSeq(summed, LAMBDA a, b : a[1] < b[1])
    IN  IF Cardinality({Known(clock(log[i])) : i \in 1..Len(log)}) = Len(log)
        THEN [i \in 1..Len(log) |-> sorted[i][2]]
        ELSE Assert(FALSE, "CausalOrder of a log with two equal clocks, which are in no order")
====

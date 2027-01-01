---- MODULE ScopeSureB ----
EXTENDS Integers, Sequences, FiniteSets, TLC, ScopeSureA
CONSTANT k
Pair(a, b) == <<a, b>>
With(F(_, _), a, b) == F(a, b)
a ++ b == a
Of[i \in {1}] == k
D1 == [a |-> k, b |-> c]
D2 == IF k = 2 THEN c ELSE 0
D3 == {c} \cup {k}
D4 == Append(<<k>>, c)
D5 == k..c
D6 == <<k, c>>[2]
D7 == [i \in {1} |-> <<k, c>>]
D8 == [<<1, c>> EXCEPT ![1] = k]
D9 == [[a |-> 1, b |-> c] EXCEPT !.a = k]
D10 == LET y == k IN <<y, c>>
D11 == LET f(a) == <<a, c>> IN f(k)
D12 == LET f[i \in {1}] == k IN <<c, f[1]>>
D13 == <<c, c \in {k, c}>>
D14 == <<c, k = 1 /\ FALSE>>
D15 == <<c, k = 2 \/ FALSE>>
D16 == <<c, k = 1 => FALSE>>
D17 == <<c, TRUE <=> k = 1>>
D18 == <<c, ~(k = 1)>>
D19 == <<c, -k>>
D20 == <<c, UNION {{k}}>>
D21 == <<c, \A i \in {}, j \in {k} : TRUE>>
D22 == <<c, \E i \in {1} : k = i>>
D23 == <<c, CHOOSE i \in {k} : TRUE>>
D24 == <<c, {i \in {1} : k = i}>>
D25 == <<c, {k : i \in {1}}>>
D26 == <<c, [{1} -> {k}]>>
D27 == <<c, [a : {k}]>>
D28 == <<c, {} \X {k}>>
D29 == <<c, CASE k = 2 -> 1 [] OTHER -> 2>>
D30 == <<c, [a |-> k, b |-> 1].b>>
D31 == <<c, SelectSeq(<<k>>, LAMBDA q : TRUE)>>
D32 == <<c, Cardinality({k})>>
D33 == <<c, 1 :> k>>
D34 == Pair(k, c)
D35 == <<c, k ++ 1>>
D36 == <<c, With(LAMBDA a, b : b, 1, k)>>
D37 == With(Append, <<k>>, c)
D38 == <<c, Of>>
D39 == <<c, Of[1]>>
D40[i \in {1}] == <<k, c>>
====

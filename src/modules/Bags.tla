---- MODULE Bags ----
\* TLC's standard module: a bag is a function to how many copies of each element it has, 1 or more.
\* Where TLC refuses what isn't a bag, so does this. It has TLC's names, in no order: src/modules.rs has that.
EXTENDS TLC
LOCAL INSTANCE Naturals

IsABag(B) == B \in [DOMAIN B -> Nat \ {0}]

BagToSet(B) == DOMAIN B

SetToBag(S) == [e \in S |-> 1]

BagIn(e, B) == e \in DOMAIN B

EmptyBag == <<>>

CopiesIn(e, B) == IF BagIn(e, B) THEN B[e] ELSE 0

B1 (+) B2 ==
  IF Assert(IsABag(B1), "the first argument of (+) isn't a bag") /\ Assert(IsABag(B2), "the second argument of (+) isn't a bag")
  THEN [e \in DOMAIN B1 \cup DOMAIN B2 |-> CopiesIn(e, B1) + CopiesIn(e, B2)]
  ELSE EmptyBag

B1 (-) B2 ==
  [e \in {d \in DOMAIN B1 : B1[d] > CopiesIn(d, B2)} |-> B1[e] - CopiesIn(e, B2)]

LOCAL Sum(f) ==
  LET DSum[S \in SUBSET DOMAIN f] ==
        IF S = {} THEN 0 ELSE LET elt == CHOOSE e \in S : TRUE IN f[elt] + DSum[S \ {elt}]
  IN  DSum[DOMAIN f]

BagUnion(S) == [e \in UNION {DOMAIN B : B \in S} |-> Sum([B \in S |-> CopiesIn(e, B)])]

B1 \sqsubseteq B2 ==
  /\ DOMAIN B1 \subseteq DOMAIN B2
  /\ \A e \in DOMAIN B1 : B1[e] <= B2[e]

SubBag(B) ==
  LET RSB[S \in SUBSET DOMAIN B] ==
        IF S = {}
        THEN {EmptyBag}
        ELSE LET x == CHOOSE x \in S : TRUE
                 Less == RSB[S \ {x}]
             IN  Less \cup {[y \in DOMAIN f \cup {x} |-> IF y = x THEN i ELSE f[y]] : f \in Less, i \in 1..B[x]}
  IN  IF Assert(IsABag(B), "the argument of SubBag isn't a bag") THEN RSB[DOMAIN B] ELSE {}

BagOfAll(F(_), B) == [e \in {F(d) : d \in DOMAIN B} |-> Sum([d \in DOMAIN B |-> IF F(d) = e THEN B[d] ELSE 0])]

BagCardinality(B) == IF Assert(IsABag(B), "the argument of BagCardinality isn't a bag") THEN Sum(B) ELSE 0
====

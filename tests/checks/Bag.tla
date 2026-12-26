---- MODULE Bag ----
\* TLC's standard module Bags: messages in flight, where the same one may be there twice.
EXTENDS Integers, Bags
CONSTANT Most
VARIABLES net, got
Init == net = EmptyBag /\ got = SetToBag({})
Send(m) == BagCardinality(net) < Most /\ net' = net (+) SetToBag({m}) /\ got' = got
Take(m) == BagIn(m, net) /\ net' = net (-) SetToBag({m}) /\ got' = [e \in {m} |-> 1]
Next == \E m \in {"a", "b", "c"} : Send(m) \/ Take(m)

Bags2 == IsABag(net) /\ IsABag(got) /\ BagToSet(net) \subseteq {"a", "b", "c"}
Half == {b \in SubBag(net) : BagCardinality(b) = 1}
Parts == \A b \in SubBag(net) : b \sqsubseteq net /\ (net (-) b) (+) b = net
Whole == BagUnion({net, got}) = (IF net = got THEN net ELSE net (+) got)
Counts == \A m \in {"a", "b", "c"} : CopiesIn(m, net) = IF BagIn(m, net) THEN net[m] ELSE 0
Kind(m) == IF m = "a" THEN "k" ELSE "l"
Same == LET kinds == BagOfAll(Kind, net) IN CopiesIn("k", kinds) = CopiesIn("a", net) /\ BagCardinality(kinds) = BagCardinality(net)
Few == CopiesIn("b", net) < 2
\* `Sum` is Bags' own, and not to be had here.
Sum == Half = {} <=> net = EmptyBag
\* For the config, which changes nothing inside of Bags with them.
Small == 0..1
Seven(m, b) == 7
NotABag == net = EmptyBag \/ BagCardinality([m \in DOMAIN net |-> 0]) >= 0
====

---- MODULE ScopeLooked ----
\* TLC looks a variable up where it is used, not where that is written: what a nested module has for one that is declared
\* around it too is what the definitions around it read, when it is they that the module uses.
EXTENDS Integers, ScopeRead
Plain == x
Of(a) == <<a, x>>
RECURSIVE Down(_)
Down(n) == IF n = 0 THEN x ELSE Down(n - 1)
Nest == <<Plain>>
N == INSTANCE ScopeBase WITH b <- x
---- MODULE Leaf ----
Seen == <<x, Plain>>
====
---- MODULE Mid ----
EXTENDS ScopeVars
I == INSTANCE Leaf
Seen == I!Seen
Args == <<Of(x), Of(2)>>
Named == <<N!Bv, x>>
Other == <<Read, x>>
Deep == Down(2)
J == INSTANCE ScopeBase WITH b <- Plain
With == J!Bv
Chain == <<Nest, x>>
Ours == x
---- MODULE Low ----
EXTENDS ScopeVars
Got == <<x, Plain, Ours>>
====
K == INSTANCE Low WITH x <- x + 100
Lower == <<K!Got, Ours>>
====
J == INSTANCE Mid WITH x <- 4
Ten == INSTANCE Mid WITH x <- x + 10
Twenty == INSTANCE Mid WITH x <- x + 20
Init == x = 1
Next == UNCHANGED x
Kept == J!Seen = <<4, 4>>
Args == J!Args = <<<<4, 4>>, <<2, 4>>>>
Named == J!Named = <<4, 4>>
Other == J!Other = <<4, 4>>
Deep == J!Deep = 4
With == J!With = 4
Twice == <<Ten!Chain, Twenty!Chain, Nest>> = <<<<<<11>>, 11>>, <<<<21>>, 21>>, <<1>>>>
Lower == J!Lower = <<<<104, 104, 104>>, 4>>
Own == <<Plain, Of(2), Down(2), Nest, N!Bv>> = <<1, <<2, 1>>, 1, <<1>>, 1>>
====

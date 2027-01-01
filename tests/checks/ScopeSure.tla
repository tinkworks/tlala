---- MODULE ScopeSure ----
\* Each definition of ScopeSureB is sure to take `k`, which the config gives no value, in its own way: TLC fails to work it
\* out before the first state, and then looks `c` up where it is used, where the instance has 5.
EXTENDS ScopeSureA, Integers, Sequences, TLC
VARIABLE x
Z == INSTANCE ScopeSureC WITH c <- 5, k <- 2
Init == x = 1
Next == UNCHANGED x
Kept == Z!All = <<
    [a |-> 2, b |-> 5], 5, {2, 5}, <<2, 5>>, 2..5, 5,
    <<<<2, 5>>>>, <<2, 5>>, [a |-> 2, b |-> 5], <<2, 5>>, <<2, 5>>, <<5, 2>>,
    <<5, TRUE>>, <<5, FALSE>>, <<5, TRUE>>, <<5, TRUE>>, <<5, FALSE>>, <<5, TRUE>>,
    <<5, -2>>, <<5, {2}>>, <<5, TRUE>>, <<5, FALSE>>, <<5, 2>>, <<5, {}>>,
    <<5, {2}>>, <<5, {<<2>>}>>, <<5, {[a |-> 2]}>>, <<5, {}>>, <<5, 1>>, <<5, 1>>,
    <<5, <<2>>>>, <<5, 1>>, <<5, <<2>>>>, <<2, 5>>, <<5, 2>>, <<5, 2>>,
    <<2, 5>>, <<5, <<2>>>>, <<5, 2>>, <<<<2, 5>>>>>>
NotKept == x = 0 \/ ~Kept
====

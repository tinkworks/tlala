---- MODULE LetNested ----
\* An INSTANCE in a LET of a module that is written in this file, as TLC takes it.
EXTENDS Naturals
CONSTANT C
VARIABLE x
Around == <<C, x>>
---- MODULE Leaf ----
CONSTANT D
VARIABLE y
Two == 2
Seen == <<D, y, Around>>
Plus(a) == a + D + y
====
\* In a module beside it: with what is around the LET put in, an argument and a name of the LET too.
---- MODULE Beside ----
CONSTANT E
Put(a) == LET p == a + x
              I == INSTANCE Leaf WITH D <- a, y <- p
          IN <<I!Seen, I!Plus(p), I!Two>>
Given(a) == LET I(D) == INSTANCE Leaf WITH y <- x + a IN I(E)!Seen
Bound == {LET I == INSTANCE Leaf WITH D <- i, y <- x IN I!Plus(i) : i \in {1, E}}
====
B == INSTANCE Beside WITH E <- 7
\* In one further in than the other.
---- MODULE Outer ----
---- MODULE Inner ----
Got == LET I == INSTANCE Leaf WITH D <- C, y <- x + 1 IN I!Seen
====
N == INSTANCE Inner
====
O == INSTANCE Outer
\* In the one that it is written in, where SANY finds it as a unit is an INSTANCE of it too.
L == INSTANCE Leaf WITH D <- 3, y <- x
Own == LET I == INSTANCE Leaf WITH D <- 4, y <- x + 2 IN <<I!Seen, L!Seen>>
Init == x = 0
Next == x < 2 /\ x' = x + 1
Put == B!Put(5) = <<<<5, 5 + x, <<2, x>>>>, 15 + 2 * x, 2>>
Given == B!Given(1) = <<7, x + 1, <<2, x>>>>
Bound == B!Bound = {2 + x, 14 + x}
Deeper == O!N!Got = <<2, x + 1, <<2, x>>>>
Inside == Own = <<<<4, x + 2, <<2, x>>>>, <<3, x, <<2, x>>>>>>
Low == B!Put(5)[2] < 19
====

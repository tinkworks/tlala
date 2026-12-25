---- MODULE Refine ----
\* Two digits that refine one counter, through an instance; parts of definitions; an instance in a LET.
EXTENDS Naturals
VARIABLES hi, lo
vars == <<hi, lo>>
Init == hi = 0 /\ lo = 0
Low == lo < 1 /\ lo' = lo + 1 /\ UNCHANGED hi
High == lo = 1 /\ lo' = 0 /\ hi' = (hi + 1) % 2
Skip == lo = 1 /\ lo' = 0 /\ hi' = 1
Next == Low \/ High
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Wrong == Init /\ [][Low \/ Skip]_vars /\ WF_vars(Low \/ Skip)
C == INSTANCE Counter WITH n <- 2 * hi + lo, Max <- 3
D(m) == INSTANCE Counter WITH n <- lo, Max <- m
Refines == C!Spec
\* What is given for the variable is a name for one.
bar == hi
H == INSTANCE Counter WITH n <- bar, Max <- 1
Tops == H!Spec
Bounded == C!Bounded /\ D(1)!Bounded /\ (LET E == INSTANCE Counter WITH n <- hi, Max <- 1 IN E!Bounded)
Parts == /\ hi \in 0..1
         /\ lo \in 0..1
First == Parts!1 /\ Parts!2 /\ Parts!:
Every == \A m \in 1..2 : D(m)!Bounded
====

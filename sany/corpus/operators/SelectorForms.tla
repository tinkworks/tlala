Text on the header's line, before it. ---- MODULE SelectorForms ----
\* What follows a `!`, and the temporal quantifiers: SANY's parser accepts them all, and tlala says that
\* it doesn't read them yet (exit 4) once it has parsed the rest.
EXTENDS Naturals
VARIABLE v
I(n) == INSTANCE Naturals
Names == I(1)!Op /\ I(1)!F(2, LAMBDA y : y)!G /\ I(1)!TRUE
Symbols == I(1)!+(1, 2) = I(1)!-.(1) + Fold(I(1)!\cup, I(1)!SUBSET(v))
Parts == F(1)!1!<<!>>!@!: /\ F!(2)!2 /\ F(LAMBDA y : y)!(1)!1
Of == TRUE!a /\ @!a /\ +(1, 2)!1 /\ I(1)!f[1].b' = 1
Labeled == I(1)!L(v) :: 1
Actions == [I(1)!A]_I(1)!v /\ WF_I(1)!v(I(1)!A) /\ SF_(I(1)!v)(I(1)!A)
Hidden == \AA y, z : \EE w : y = I(1)!Op
List ==
  /\ I(1)!a
     !b
  /\ [y |-> ( \/ I(1)!a
              \/ I(1)!b
     )]
THEOREM T == I(1)!Op
<1>1. TRUE
<1> QED BY <1>1!1, <1>1(LAMBDA y : y)!:, I(1)!T DEF I(1)!Op, +(1, 2)!1
====

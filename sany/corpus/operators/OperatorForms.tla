---- MODULE OperatorForms ----
EXTENDS Naturals
LOCAL INSTANCE FiniteSets
CONSTANTS _**_, -. _, _^#, Base, _(+)_
RECURSIVE _++_
VARIABLE x

\* Every user-definable infix symbol, defined.
a & b == a
a && b == a
a $ b == a
a $$ b == a
a ?? b == a
a !! b == a
a | b == a
a || b == a
a %% b == a
a ## b == a
a ++ b == IF a = 0 THEN b ELSE (a - 1) ++ b
a -- b == a
a // b == a
a ^^ b == a
a |- b == a
a |= b == a
a -| b == a
a =| b == a
a <: b == a
a := b == a
a ::= b == a
a ... b == a
a (-) b == a
a (.) b == a
a (/) b == a
a (\X) b == a
a \oplus b == a
a \uplus b == a
a \sqcap b == a
a \sqcup b == a
a \wr b == a
a \star b == a
a \bigcirc b == a
a \bullet b == a
a \sim b == a
a \simeq b == a
a \ll b == a
a \gg b == a
a \asymp b == a
a \approx b == a
a \cong b == a
a \sqsubset b == a
a \sqsupset b == a
a \sqsupseteq b == a
a \doteq b == a
a \propto b == a
a \prec b == a
\* Prefix and postfix.
-. a == 0 - a
~ a == a
a ^+ == a
a ^* == a

Uses ==
  /\ (1 & 2) && 3 = 1
  /\ (1 $ 2) ?? (3 $$ 4) = 1
  /\ 1 | 2 = 1 || 2
  /\ (1 %% 2) ## 3 = 1
  /\ 1 ++ 2 -- 3 = 1 (+) 2 (-) 3
  /\ (1 // 2) ^^ 3 = 1
  /\ 1 |- 2 /\ 1 |= 2 /\ 1 -| 2 /\ 1 =| 2 /\ 1 := 2 /\ 1 ::= 2
  /\ 1 <: 2 /\ 1 \sim 2 /\ 1 \approx 2 /\ 1 \sqsupseteq 2
  /\ (1 \oplus 2) \ominus ((3 \odot 4) \oslash 5) = 1 \otimes 2
  /\ x^+ = x^* /\ x^#' = x
  /\ -x = 0

\* An operator's symbol as a parameter, and as an argument.
Fold(F(_, _), id, S) == IF S = {} THEN id ELSE LET e == CHOOSE y \in S : TRUE IN F(e, id)
IsAbelian(G, Id, _+_) == \A a, b \in G : a + b = b + a
Shift(-. _, F(_), _^+) == 0
Sum(S) == Fold(+, 0, S)
Meet(Ss) == Fold(\intersect, Base, Ss)
IsOrdered(R(_, _), S) == \A a, b \in S : R(a, b) \/ R(b, a)
Ordered == IsOrdered(<, {1, 2})
Apply(F(_, _)) == F(1, 2)
Ops == Apply(\cup) /\ Apply(=) /\ Apply(-) /\ Apply(++) /\ Apply(\oplus) /\ Apply((+))
Prefixes(P(_)) == P(1)
Pre == Prefixes(~) /\ Prefixes(-.) /\ Prefixes(SUBSET) /\ Prefixes(^+) /\ Prefixes(')

\* Labels.
Labeled(i) ==
  \/ P0:: \A j \in 1..i : j > 0
  \/ P1(i):: x' = i
  \/ /\ UP:: x' = IF i > 0 THEN 1 ELSE 2
     /\ Q:: R:: TRUE

\* A nested module, and instances with operators substituted.
---- MODULE Inner ----
VARIABLE y
a ++ b == a
-. a == a
Step == y' = (-y) ++ 1
====
I(n) == INSTANCE Naturals
LOCAL J == INSTANCE Inner WITH y <- x, ++ <- +, -. <- -

THEOREM Defs == TRUE
<1> a \cdot b == a
<1> DEFINE a ** b == a  -. c == c  a ^+ == a
<1> a \oplus b == a
<1> INSTANCE Naturals
<1>1. Q:: TRUE
  OBVIOUS
<1> QED BY DEF ++, -., ^+, \oplus
====

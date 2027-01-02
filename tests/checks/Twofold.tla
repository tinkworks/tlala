---- MODULE Twofold ----
\* A definition without variables that holds in two ways is worked out before the first state, so a step that it allows
\* is one. Where TLC has no value of it by then, the step is two.
EXTENDS Naturals
CONSTANTS Given, Few
VARIABLE x
Either == \E i \in {1, 2} : i > 0
Or == TRUE \/ TRUE
OfConstant == \E i \in Few : i > 0
Labelled == here :: (TRUE \/ TRUE)
Short == TRUE \/ 1 = TRUE
Named == Or
Replaced == FALSE
Asks == ENABLED TRUE \/ TRUE
OfState == x < 9 \/ x < 8
Above(n) == TRUE \/ n > 0
Plain == INSTANCE TwofoldParts WITH c <- 1
Apart(c) == INSTANCE TwofoldParts
Go == x' = (x + 1) % 3
Init == Either /\ x = 0
One == Either /\ Go
OneOr == Or /\ Go
OneOfConstant == OfConstant /\ Go
OneLabelled == Labelled /\ Go
OneShort == Short /\ Go
OneNamed == Named /\ Go
OneInside == (\A i \in {1, 2} : Either) /\ Go
OneOfTwo == (Either \/ x > 9) /\ Go
OneOfInstance == Plain!Holds /\ Go
TwoOfArguments == Apart(1)!Holds /\ Go
TwoAbove == Above(1) /\ Go
TwoOfState == OfState /\ Go
TwoAsks == Asks /\ Go
TwoReplaced == Replaced /\ Go
TwoOfGiven == Given /\ Go
TwoHere == (TRUE \/ TRUE) /\ Go
TwoOfLet == LET P == INSTANCE TwofoldParts WITH c <- 1 IN P!Holds /\ Go
Next == One \/ OneOr \/ OneOfConstant \/ OneLabelled \/ OneShort \/ OneNamed \/ OneInside \/ OneOfTwo \/ OneOfInstance \/ TwoOfArguments
  \/ TwoAbove \/ TwoOfState \/ TwoAsks \/ TwoReplaced \/ TwoOfGiven \/ TwoHere \/ TwoOfLet
====

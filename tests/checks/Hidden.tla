---- MODULE Hidden ----
\* What `LOCAL` keeps in a module, which of two definitions of a name counts, and which definition a line of the
\* config is about.
EXTENDS Naturals, HiddenOne, HiddenTwo
CONSTANT C
VARIABLE x
LOCAL Lim == 3

---- MODULE Within ----
CONSTANT D
LOCAL Own == 1
Low(n) == n < Lim + Own + D
====

I == INSTANCE HiddenBoth
J == INSTANCE HiddenOne
S == INSTANCE Naturals
W == INSTANCE Within WITH D <- 0

Small == {0, 1, 2}
Three == 3
Init == x = 0
Next == x < 8 /\ x' = x + 1

Visible == x < Hid
InLet == LET L == INSTANCE HiddenLet IN x < L!Hid
Ranged == x \in Nat
Constant == x < C
InModule == Under(x)
Typed == x = 4 => ~Ty(x)
Member == x = 4 => x \notin S!Nat
MemberTyped == x = 4 => ~J!Ty(x)
First == x < I!Hid
FirstInside == I!Below(x)
Nested == W!Low(x)
====

---- MODULE Layers ----
\* Sets that can't be listed, within each other: each takes no longer than the one within it.
EXTENDS Naturals
VARIABLE x
S0 == {k \in Nat : k >= 0}
S1 == (S0 \cap Nat) \ {99}
S2 == (S1 \cap Nat) \ {99}
S3 == (S2 \cap Nat) \ {99}
S4 == (S3 \cap Nat) \ {99}
S5 == (S4 \cap Nat) \ {99}
S6 == (S5 \cap Nat) \ {99}
S7 == (S6 \cap Nat) \ {99}
S8 == (S7 \cap Nat) \ {99}
S9 == (S8 \cap Nat) \ {99}
S10 == (S9 \cap Nat) \ {99}
S11 == (S10 \cap Nat) \ {99}
S12 == (S11 \cap Nat) \ {99}
S13 == (S12 \cap Nat) \ {99}
S14 == (S13 \cap Nat) \ {99}
S15 == (S14 \cap Nat) \ {99}
S16 == (S15 \cap Nat) \ {99}
S17 == (S16 \cap Nat) \ {99}
S18 == (S17 \cap Nat) \ {99}
S19 == (S18 \cap Nat) \ {99}
S20 == (S19 \cap Nat) \ {99}
F0 == {k \in Nat : k < 100}
F1 == {k \in F0 : k /= 90 + 1}
F2 == {k \in F1 : k /= 90 + 2}
F3 == {k \in F2 : k /= 90 + 3}
F4 == {k \in F3 : k /= 90 + 4}
F5 == {k \in F4 : k /= 90 + 5}
F6 == {k \in F5 : k /= 90 + 6}
F7 == {k \in F6 : k /= 90 + 7}
F8 == {k \in F7 : k /= 90 + 8}
F9 == {k \in F8 : k /= 90 + 9}
F10 == {k \in F9 : k /= 90 + 10}
F11 == {k \in F10 : k /= 90 + 11}
F12 == {k \in F11 : k /= 90 + 12}
F13 == {k \in F12 : k /= 90 + 13}
F14 == {k \in F13 : k /= 90 + 14}
F15 == {k \in F14 : k /= 90 + 15}
F16 == {k \in F15 : k /= 90 + 16}
F17 == {k \in F16 : k /= 90 + 17}
F18 == {k \in F17 : k /= 90 + 18}
F19 == {k \in F18 : k /= 90 + 19}
F20 == {k \in F19 : k /= 90 + 20}
M0 == F0
M1 == {k \in (M0 \cup {5}) : k /= 90 + 1}
M2 == {k \in (M1 \cup {5}) : k /= 90 + 2}
M3 == {k \in (M2 \cup {5}) : k /= 90 + 3}
M4 == {k \in (M3 \cup {5}) : k /= 90 + 4}
M5 == {k \in (M4 \cup {5}) : k /= 90 + 5}
M6 == {k \in (M5 \cup {5}) : k /= 90 + 6}
M7 == {k \in (M6 \cup {5}) : k /= 90 + 7}
M8 == {k \in (M7 \cup {5}) : k /= 90 + 8}
M9 == {k \in (M8 \cup {5}) : k /= 90 + 9}
M10 == {k \in (M9 \cup {5}) : k /= 90 + 10}
M11 == {k \in (M10 \cup {5}) : k /= 90 + 11}
M12 == {k \in (M11 \cup {5}) : k /= 90 + 12}
M13 == {k \in (M12 \cup {5}) : k /= 90 + 13}
M14 == {k \in (M13 \cup {5}) : k /= 90 + 14}
M15 == {k \in (M14 \cup {5}) : k /= 90 + 15}
M16 == {k \in (M15 \cup {5}) : k /= 90 + 16}
M17 == {k \in (M16 \cup {5}) : k /= 90 + 17}
M18 == {k \in (M17 \cup {5}) : k /= 90 + 18}
M19 == {k \in (M18 \cup {5}) : k /= 90 + 19}
M20 == {k \in (M19 \cup {5}) : k /= 90 + 20}
U0 == {k \in Nat : k /= 3}
U1 == {k \in U0 : k > 1} \cup U0
U2 == {k \in U1 : k > 1} \cup U1
U3 == {k \in U2 : k > 1} \cup U2
U4 == {k \in U3 : k > 1} \cup U3
U5 == {k \in U4 : k > 1} \cup U4
U6 == {k \in U5 : k > 1} \cup U5
U7 == {k \in U6 : k > 1} \cup U6
U8 == {k \in U7 : k > 1} \cup U7
U9 == {k \in U8 : k > 1} \cup U8
U10 == {k \in U9 : k > 1} \cup U9
Init == x = 0
Next == x < 5 /\ x' = x + 1
Caps == x \in S20
Filters == x \in F20
CapsFew == x + 95 \in S20
Is(v, S) == v \in S
InLet == LET P == {k \in Nat : k > x} IN x + 1 \in P /\ x \notin P
InLetFew == LET P == {k \in Nat : k < 3} IN x \in P \cap Nat
Argument == Is(x, {k \in Nat : k < 3})
Twice(S) == {k \in S : k > 1} \cup {k \in S : k /= 3}
Mixed == x + 1 \in M20
Unions == x \in U10
Arguments == x \in Twice(Twice(Twice(Twice(Twice(Twice({k \in Nat : k /= 4}))))))
RECURSIVE Without(_, _, _)
Without(A, B, n) == IF n = 0 THEN x + 1 \in A /\ x + 1 \notin B ELSE Without({k \in A : k /= 90 + n}, B, n - 1)
Kept == Without({k \in Nat : k > 0}, {k \in Nat : k > 5}, 20)
Unlisted == x \in 0..5 \cup UNION {{k \in Nat : k > 5}, {7}}
Bounds == 3 \in {y \in 1..{k \in Nat : k > 9} : TRUE}
Lazily == {x + 1} \in {s \in SUBSET (1..9) : (CHOOSE y \in s : TRUE) < 4}
====

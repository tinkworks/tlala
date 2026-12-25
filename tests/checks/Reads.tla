---- MODULE Reads ----
\* A condition on what is in a set that is made of a variable's: its answer is remembered by what it read, so it
\* has to be asked again when the variable changes. `n` gives each answer many states to be remembered in.
EXTENDS Naturals
VARIABLES s, t, n, hits
Init == s = {} /\ t = {} /\ n = 0 /\ hits = 0
Tick == n < 60 /\ n' = n + 1 /\ UNCHANGED <<s, t, hits>>
Add == \E i \in 1..3 : i \notin s /\ s' = s \cup {i} /\ UNCHANGED <<t, n, hits>>
AddT == \E i \in 1..3 : i \notin t /\ t' = t \cup {i} /\ UNCHANGED <<s, n, hits>>
Hit(is) == hits < 3 /\ is /\ hits' = hits + 1 /\ UNCHANGED <<s, t, n>>
Minus == 1 \in (s \ {2})
Cap == 1 \in (s \cap {1, 2})
CapRight == 1 \in ({1, 2} \cap s)
MinusRight == 1 \notin ({1, 2} \ s)
Both == 1 \in (s \ t)
Natural == 1 \in (s \cap Nat)
Cup == <<1>> \in ({<<i>> : i \in s} \cup {<<2>>})
Union == 1 \in UNION {s, 2..3}
Other == Tick \/ Add \/ AddT
NextMinus == Other \/ Hit(Minus)
NextCap == Other \/ Hit(Cap)
NextCapRight == Other \/ Hit(CapRight)
NextMinusRight == Other \/ Hit(MinusRight)
NextBoth == Other \/ Hit(Both)
NextNatural == Other \/ Hit(Natural)
NextCup == Other \/ Hit(Cup)
NextUnion == Other \/ Hit(Union)
Few == hits < 4
====

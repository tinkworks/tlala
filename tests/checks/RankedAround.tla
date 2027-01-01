---- MODULE RankedAround ----
\* A nested module's instances have names that are around it, which SANY leaves out of its table. These are as many names as the
\* table holds before it grows once more, so one too many is another order.
EXTENDS Ranked, AroundNaming
K == INSTANCE AroundFoo
INSTANCE AroundBar
---- MODULE Named ----
K == INSTANCE AroundAnother
====
---- MODULE Unnamed ----
INSTANCE AroundBar
Own == 1
====
---- MODULE Extended ----
I == INSTANCE AroundBar
====
N == INSTANCE Named
U == INSTANCE Unnamed
E == INSTANCE Extended
D1 == 1
D2 == 2
D3 == 3
D4 == 4
D5 == 5
D6 == 6
D7 == 7
D8 == 8
D9 == 9
D10 == 10
D11 == 11
D12 == 12
D13 == 13
D14 == 14
D15 == 15
D16 == 16
D17 == 17
D18 == 18
D19 == 19
====

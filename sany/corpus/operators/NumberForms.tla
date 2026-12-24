---- MODULE NumberForms ----
EXTENDS Integers
CONSTANTS r, S

\* A number in another base: `\b`, `\o` or `\h`, in either case.
Bases == <<\b101, \B101, \o17, \O17, \hFF, \H1f>>

\* A decimal is a number, `.` and a number, with or without space around the dot.
Decimals == <<1.5, 10.25, 1 .5, 1. 5, 1 . 5, 1 (* a *) . (* b *) 5, -1.5>>
DecimalBases == <<\b1.5, \o7.5, \h1.5, 1.\b1>>
OnTwoLines ==
  /\ 1
     .5 = 2
  /\ TRUE

\* Not decimals: a range, and fields whose names begin with a digit.
Range == 1..5
Ranges == 1.5..2.5
Fields == <<r.1a, 1.5a, 1.5e3, 1.5_a, 1.5.a>>

\* Not a number: `\o` alone.
a \o b == a
Closures == <<S^+, S^*, S^#, 1.5^+>>
====

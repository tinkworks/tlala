---- MODULE AroundReplaced ----
\* The config puts `Seen` in place of `d`, and that reads an instance with an expression for its argument, whose module has an
\* instance that reads `d` again, through `Sum`. To follow what one reads comes back to where it began, in a new instance each time.
EXTENDS Naturals, AroundEachOtherCon
CONSTANT d
VARIABLE x
Sum == d + x
---- MODULE Lib ----
CONSTANT k
Of == k
====
---- MODULE Mid ----
EXTENDS AroundEachOtherCon
INSTANCE Lib WITH k <- Sum
Own == c
====
J(p) == INSTANCE Mid WITH c <- p + 1
Seen == J(1)!Own
Init == x = 0
Next == x' = 1 - x
Plain == J(2)!Own = 3
Replaced == d = 2
Through == J(2)!Of = 2 + x
====

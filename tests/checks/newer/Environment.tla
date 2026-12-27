---- MODULE Environment ----
\* The environment, and numbers in it. Every run has a PATH, and none has the other name.
EXTENDS Integers, IOUtils, TLC
VARIABLE x
ASSUME /\ "PATH" \in DOMAIN IOEnv /\ IOEnv.PATH = IOEnv["PATH"] /\ IOEnv.PATH # ""
       /\ "TLALA_HAS_NO_SUCH" \notin DOMAIN IOEnv
Size == IF "TLALA_HAS_NO_SUCH" \in DOMAIN IOEnv THEN atoi(IOEnv.TLALA_HAS_NO_SUCH) ELSE atoi("4")
ASSUME /\ atoi("0") = 0 /\ atoi("-7") = -7 /\ atoi("+7") = 7 /\ atoi("007") = 7 /\ atoi("-0") = 0
       /\ atoi("2147483647") = 2147483647 /\ \A i \in -20..20 : atoi(ToString(i)) = i
Init == x = 0
Next == x' = (x + 1) % Size
Below == x < Size
Word == x < 2 \/ atoi("a") = 1
Blank == x < 2 \/ atoi(" 1") = 1
Large == x < 2 \/ atoi("2147483648") = 1
Inside == LET IO == INSTANCE IOUtils IN IO!atoi(ToString(x)) = x
InsideAll == LET IO == INSTANCE IOUtils IN x < 9 /\ "PATH" \in DOMAIN IO!IOEnv
Number == x < 2 \/ atoi(1) = 1
====

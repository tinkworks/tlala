---- MODULE Negates ----
\* Operators of its own: a prefix one that reads a variable, and recursive ones in a LET.
EXTENDS Naturals
VARIABLES x, y
-. a == x + a
Below == -1
RECURSIVE Up(_)
Up(n) == LET f[i \in 0..(IF n = 0 THEN 1 ELSE Up(n - 1))] == i IN f[1] + n
Sum(n) == LET RECURSIVE _ ++ _
              a ++ b == IF b = 0 THEN a ELSE (a + 1) ++ (b - 1)
          IN n ++ 2
Most(n) == LET RECURSIVE _^+
               a^+ == IF a > 5 THEN a ELSE (a + 1)^+
           IN n^+
Deep(n) == LET RECURSIVE g(_)
               g(m) == LET h[i \in 0..(IF m = 0 THEN 1 ELSE g(m - 1))] == i IN h[1] + m
           IN g(n)
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 4 /\ y' = Below
Same == -1 = x + 1 /\ Sum(x) = x + 2 /\ Most(x) = 6 /\ Up(x) = 1 + x /\ Deep(x) = 1 + x
Low == y < 4
NotDeep == Deep(x) < 4
====

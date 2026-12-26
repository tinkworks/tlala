---- MODULE LetFunctions ----
\* Recursive functions and operators of a LET that use each other, and what is around them.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Chained(i) == LET f[n \in 0..1] == IF n = 0 THEN i ELSE f[n - 1]
                  g[n \in 0..1] == IF n = 0 THEN f[1] ELSE g[n - 1]
              IN g[1]
Next == \E i \in {1, 2} : x < 3 /\ x' = x + Chained(i)
Low == x < 2
Sum(m) == LET fact[n \in 0..m] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
              sum[n \in DOMAIN fact] == IF n = 0 THEN fact[0] ELSE sum[n - 1] + fact[n]
              RECURSIVE Up(_)
              Up(n) == IF n = m THEN sum[n] ELSE Up(n + 1)
              Twice(n) == 2 * fact[n]
              RECURSIVE Down(_)
              Down(n) == IF n = 0 THEN Twice(m) ELSE Down(n - 1)
          IN <<sum[m], Up(0), Down(m), DOMAIN sum>>
Right == /\ Sum(0) = <<1, 1, 2, {0}>>
         /\ Sum(3) = <<10, 10, 12, 0..3>>
         /\ \E i \in {x} : Sum(i)[4] = 0..x
====

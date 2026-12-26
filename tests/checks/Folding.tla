---- MODULE Folding ----
\* Recursive operators that take operators: as a definition, in a LET, in an instance with arguments, and with primes.
EXTENDS Naturals, Sequences
VARIABLE x
RECURSIVE Fold(_, _, _)
Fold(op(_, _), acc, s) == IF s = <<>> THEN acc ELSE Fold(op, op(acc, Head(s)), Tail(s))
RECURSIVE FoldSet(_, _, _)
FoldSet(op(_, _), acc, S) ==
    IF S = {} THEN acc ELSE LET e == CHOOSE e \in S : \A f \in S : e <= f IN FoldSet(op, op(e, acc), S \ {e})
Add(a, b) == a + b
AddX(a, b) == a + b + x
Twice(T(_), a) == T(T(a))
I(c) == INSTANCE FoldingIn
Init == x = 0
Next == x' = Fold(LAMBDA a, b : a + b, 0, <<x, 1>>) % 4
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Sums == /\ Fold(Add, x, <<1, 2, 3>>) = x + 6
        /\ Fold(+, x, <<1, 2, 3>>) = x + 6
        /\ Fold(AddX, 0, <<1, 2, 3>>) = 6 + 3 * x
        /\ \A k \in 0..2 : Fold(LAMBDA a, b : a + b * k + x, 0, <<1, 2>>) = 3 * k + 2 * x
        /\ FoldSet(Add, 0, 0..x) = (x * (x + 1)) \div 2
SumsFew == FoldSet(Add, 0, 0..x) < 6
\* One in another, in what it is given and in an argument.
Nested == /\ Fold(LAMBDA a, s : Fold(LAMBDA b, c : b + c + a, 0, s), 0, <<<<1, 2>>, <<x>>>>) = x + 3
          /\ Twice(LAMBDA a : Twice(LAMBDA b : a + b, x), 1) = 4 + 3 * x
InLet == LET RECURSIVE G(_, _)
             G(T(_), n) == IF n = 0 THEN x ELSE T(G(T, n - 1))
             more(a) == a + 1
         IN  G(more, 3) = x + 3 /\ G(LAMBDA a : a + x, 2) = 3 * x
InInstance == I(x)!Keep(AddX, 2) = x /\ I(x + 1)!Plus = x + 3
Primed == [][/\ Fold(LAMBDA a, b : a + b + x, 0, <<1, x>>)' = 1 + 3 * x'
             /\ Fold(LAMBDA a, b : a + b + x', 0, <<1, x>>) = 1 + 2 * x' + x]_x
PrimedFew == [][Fold(AddX, 0, <<1>>)' < 4]_x
Can == ENABLED (x' \in 0..5 /\ Fold(Add, 0, <<x', 1>>) = x + 1)
Live == LET RECURSIVE G(_, _)
            G(T(_), n) == IF n = 0 THEN x ELSE T(G(T, n - 1))
        IN  []<>(G(LAMBDA a : a + 1, 2) = 4) /\ []<>(Fold(Add, x, <<1>>) = 2)
\* It uses itself in an action's place, with a prime of something else than its parameter.
RECURSIVE Moves(_, _)
Moves(To(_), n) == IF n = 0 THEN FALSE ELSE x' = To(n) \/ Moves(To, n - 1)
Moved == [][Moves(LAMBDA n : n % 4, 4)]_x
MovedFew == [][Moves(LAMBDA n : n, 3)]_x
====

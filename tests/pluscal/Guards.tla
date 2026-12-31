---- MODULE Guards ----
\* The C syntax with a `;` before `else` and `or`, and junction lists that would be read as other ones if a line
\* came to stand under another bullet: an argument's `/\` is at the column of the macro's list, and a `\/` is left
\* of the list before it.
EXTENDS Naturals

(* --algorithm Guards {
variables x = 0, on = FALSE, a = TRUE, b \in BOOLEAN;
macro put(p) {
    await /\ on => p
          /\ x < 3;
}
{
Loop:
    while (TRUE) {
    put(a /\ b);
        if (b) x := x + 1; else x := x + 2;
Turn:
        either { await x = 2 }; or on := ~on; or a := FALSE;
Leave:
        await /\ a
              /\ x = 2
          \/ x # 2;
    }
}
} *)
Bound == x <= 4
Three == x # 4
====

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
\* BEGIN TRANSLATION (chksum(pcal) = "feb29371" /\ chksum(tla) = "44671ad9")
VARIABLES x, on, a, b, pc

vars == << x, on, a, b, pc >>

Init == (* Global variables *)
        /\ x = 0
        /\ on = FALSE
        /\ a = TRUE
        /\ b \in BOOLEAN
        /\ pc = "Loop"

Loop == /\ pc = "Loop"
        /\ /\ on => (a /\ b)
           /\ x < 3
        /\ IF b
              THEN /\ x' = x + 1
              ELSE /\ x' = x + 2
        /\ pc' = "Turn"
        /\ UNCHANGED << on, a, b >>

Turn == /\ pc = "Turn"
        /\ \/ /\ x = 2
              /\ UNCHANGED <<on, a>>
           \/ /\ on' = ~on
              /\ a' = a
           \/ /\ a' = FALSE
              /\ on' = on
        /\ pc' = "Leave"
        /\ UNCHANGED << x, b >>

Leave == /\ pc = "Leave"
         /\     /\ a
                /\ x = 2
            \/ x # 2
         /\ pc' = "Loop"
         /\ UNCHANGED << x, on, a, b >>

Next == Loop \/ Turn \/ Leave

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 
Bound == x <= 4
Three == x # 4
====

---- MODULE Spin ----
\* Processes that are one loop for ever, so that there is no `pc`: Peterson's lock is below them
\* in Peterson.tla.
EXTENDS Naturals

(* --fair algorithm Spin
variables x = 0;
process P \in 1..3
begin
    a: while TRUE do
        with d \in {1, self} do
            x := (x + d) % 5;
        end with;
    end while;
end process;
end algorithm; *)
\* A check reads this after the translation is in place.
Reaches == []<>(x = 0)
Bounded == x < 5
====

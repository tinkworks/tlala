---- MODULE Couples ----
\* Fairness and properties for each two of a set, with conditions that no state changes: `a # b => WF_v(A)`.
EXTENDS Naturals, FiniteSets
CONSTANT N
VARIABLES on, order
vars == <<on, order>>
S == 1..N
\* The orders of what is on, worked out for each `order'` that is tried.
Orders == {R \in SUBSET (on \X on) :
  /\ \A a, b \in on : a = b \/ <<a, b>> \in R \/ <<b, a>> \in R
  /\ \A a, b, c \in on : <<a, b>> \in R /\ <<b, c>> \in R => <<a, c>> \in R
  /\ \A a \in on : <<a, a>> \notin R}
Order == /\ order' \in SUBSET (on' \X on')
         /\ order \subseteq order'
         /\ (\E R \in Orders : order \subseteq R)'
Init == on = {} /\ order = {}
Add(a) == a \notin on /\ on' = on \cup {a} /\ Order
Put == UNCHANGED on /\ Order
Next == Put \/ \E a \in S : Add(a)
Fair(a, b) == a # b => WF_vars(a \in on /\ b \in on /\ Put /\ (<<a, b>> \in order' \/ <<b, a>> \in order'))
Unfair == Init /\ [][Next]_vars
Spec == Unfair /\ (\A a \in S : WF_vars(Add(a))) /\ \A a, b \in S : Fair(a, b)
Join(a) == a \notin on /\ on' = on \cup {a} /\ UNCHANGED order
Joins == Unfair /\ \A a, b \in S : a # b => WF_vars(Join(a))
Full == <>(on = S)
Ordered == \A a, b \in S : a # b => <>(<<a, b>> \in order \/ <<b, a>> \in order)
First == \A a, b \in S : a < b => <>(<<a, b>> \in order)
None == \A a, b \in S : a = b \/ a # b \/ <>(<<a, b>> \in order)
Small == \A a, b \in S : a > N => <>(on = {})
Never == Unfair /\ \A a \in S : a > N \/ (a < 1 /\ []<>(on = {}))
====

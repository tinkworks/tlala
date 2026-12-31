---- MODULE LeadsBreaks ----
EXTENDS Naturals
VARIABLE x
Spec == \EE h : 
    /\ \E i \in {<<0, 1>>} : x = i[1] /\ h = i[2]
    /\ [][\E e \in {<<0, 0, 1, 1>>, <<0, 0, 2, 0>>, <<1, 0, 1, 1>>, <<1, 0, 2, 0>>, <<1, 1, 2, 1>>, <<3, 0, 0, 0>>, <<3, 0, 2, 1>>} : x = e[1] /\ h = e[2] /\ x' = e[3] /\ h' = e[4]]_<<x, h>>
Prop == (x = 0) ~> (x = 1)
====

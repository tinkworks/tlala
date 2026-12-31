---- MODULE Stops ----
EXTENDS Naturals
VARIABLE x
Spec == \EE h : 
    /\ \E i \in {<<0, 0>>, <<0, 1>>} : x = i[1] /\ h = i[2]
    /\ [][\E e \in {<<0, 0, 1, 0>>, <<1, 0, 0, 0>>} : x = e[1] /\ h = e[2] /\ x' = e[3] /\ h' = e[4]]_<<x, h>>
    /\ WF_<<x, h>>(\E e \in {<<0, 0, 1, 0>>, <<1, 0, 0, 0>>} : x = e[1] /\ h = e[2] /\ x' = e[3] /\ h' = e[4])
Prop == []<>(x = 1)
====

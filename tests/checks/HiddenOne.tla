---- MODULE HiddenOne ----
LOCAL INSTANCE Naturals
LOCAL Hid == 100
LOCAL Own == 100
Under(n) == n < Hid /\ n < Own
Ty(n) == n \in Nat
====

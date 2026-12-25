---- MODULE Reach ----
EXTENDS Naturals, GivenHelper
\* What a config says of a definition, in a module that is instanced.
VARIABLE x
I == INSTANCE GivenLow
J == INSTANCE GivenOwn
Own == 9
Two == 2
Init == x = 1
Next == x < 4 /\ x' = x + 1
IL == I!L
JL == J!L
RL == x < Lim
====

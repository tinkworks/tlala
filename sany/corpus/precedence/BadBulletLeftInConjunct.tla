---- MODULE BadBulletLeftInConjunct ----
X ==
     /\ TRUE
     /\ ( FALSE
  \/ TRUE )
====

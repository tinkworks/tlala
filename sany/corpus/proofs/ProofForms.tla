---- MODULE ProofForms ----
EXTENDS Naturals
CONSTANTS S, T
VARIABLE x

Inv == x \in S
USE DEF Inv
HIDE DEF Inv
USE MODULE Naturals, Inv DEFS Inv

LEMMA Trivial == TRUE OBVIOUS
COROLLARY TRUE BY Trivial
PROPOSITION Skipped == FALSE OMITTED
THEOREM TRUE PROOF OBVIOUS
THEOREM TRUE PROOF OMITTED
THEOREM TRUE PROOF BY ONLY Trivial DEF Inv, -., \in, ', \cup, =>
THEOREM TRUE BY

THEOREM Decls ==
  ASSUME NEW a, NEW CONSTANT b, CONSTANTS c \in S, NEW F(_, _),
         NEW VARIABLE v, VARIABLE w, STATE s, NEW ACTION A, TEMPORALS P(_),
         ASSUME a \in S PROVE a \in S,
         a = b
  PROVE  a = b
<1>1. a = b
  OBVIOUS
<1>2. SUFFICES ASSUME NEW e \in S
               PROVE  e \in S
  BY <1>1
<1>3. CASE a \in T
  <2>1. PICK y \in S, <<p, q>> \in S \X S : y = p
    BY <1>3
  <2>2. PICK z, z2 : z = z2
  <2> DEFINE G == 1
             H(k) == k
             f[k \in S] == k
  <2> HAVE a \in T
  <2> TAKE k, m \in S, <<>> \in {<<>>}
  <2>q WITNESS 1, 2 \in S
  <2>x. USE <2>1, <1>2, <1>9 DEF G
  <2> HIDE <2>2
  <2> USE ONLY TRUE
  <2>3. H(1) = 1
    PROOF
    <3>a. TRUE
    <3>b TRUE
    <3> QED BY <3>a, <3>b
  <2>q. QED BY <2>3, <2>1(1)
<1>4. TAKE n
<1>05. /\ a = a
       /\ b = b
  BY DEF Inv
<1>. TRUE
<1>* TRUE
<1>- TRUE
<1>_u. TRUE
<1>.. QED
  PROOF
  <*>1. TRUE
  <*>2. QED BY <*>1

THEOREM []ASSUME TRUE []PROVE TRUE
<+>1. TRUE
<*>. QED BY <*>1
====

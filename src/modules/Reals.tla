---- MODULE Reals ----
\* TLC's standard module, which has no real numbers: `Real` is a string, so nothing can be in it, and `/` and `Infinity`
\* have no value, unless the config says what to use for `Real` or for `Infinity`.
EXTENDS Integers

Real == "Reals"

a / b == CHOOSE m \in Real : m * b = a

Infinity == CHOOSE i : i \notin Real /\ \A r \in Real : i > r
====

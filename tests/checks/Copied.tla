---- MODULE Copied ----
EXTENDS Naturals
\* An unnamed instance of a module with a variable copies its definitions: a line for one name leaves the
\* uses inside that module.
VARIABLE x
INSTANCE CopiedLeaf
Two == 2
Init == x = 0
Next == x' = x
Own == K = 2
Uses == L = 1
Both == L + x = 2
====

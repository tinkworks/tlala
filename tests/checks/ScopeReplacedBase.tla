---- MODULE ScopeReplacedBase ----
EXTENDS Naturals
CONSTANTS Node, Hash(_)
VARIABLE x
Size == 3
Op(a) == Hash(a)
INSTANCE ScopeReplacedLib WITH S <- Size, H <- Op
====

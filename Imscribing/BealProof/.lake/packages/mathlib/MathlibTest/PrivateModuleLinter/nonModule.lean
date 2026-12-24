import Mathlib.Tactic.Linter.PrivateModule

set_option linter.privateModule true

/- Should not fire because this file does not use `module`, even though it is nonempty and has only private defs. -/

private theorem foo : True := trivial
#print axioms foo

private def bar : Bool := true

#print axioms foo
#print axioms bar

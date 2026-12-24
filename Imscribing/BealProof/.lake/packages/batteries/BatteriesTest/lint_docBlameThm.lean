import Batteries.Tactic.Lint

set_option linter.missingDocs false

-- A docstring is not needed here
structure AtLeastThirtySeven where
  -- or here
  val : Nat := 1
  /-- but is needed here -/
  prop : 37 ≤ val

/-- and here -/
theorem AtLeastThirtySeven.lt (x : AtLeastThirtySeven) : 36 < x.val := x.prop
#print axioms AtLeastThirtySeven.lt

#lint- only docBlameThm

#print axioms AtLeastThirtySeven
#print axioms AtLeastThirtySeven.lt

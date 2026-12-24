import Batteries.Tactic.Lint

-- should be ignored as the proof contains sorry
/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem Foo (h : 1 = 1) : True :=
#print axioms Foo
  sorry

#lint- only unusedArguments

#print axioms Foo

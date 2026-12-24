/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem bad_contains_sorry : True := by
#print axioms bad_contains_sorry
  have x : True := sorry
  exact True.intro

#print axioms bad_contains_sorry

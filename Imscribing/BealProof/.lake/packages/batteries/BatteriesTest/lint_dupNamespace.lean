import Batteries.Tactic.Lint

-- internal names should be ignored
theorem Foo.Foo._bar : True := trivial
#print axioms Foo.Foo._bar

#lint- only dupNamespace

#print axioms Foo.Foo._bar

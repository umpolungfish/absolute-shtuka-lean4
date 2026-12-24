import Imscribing.Paraconsistent.SixteenThreeTrilattice

structure ScaleCollapseSpace (X : Type*) where
  carrier : Type*
  restriction : ∀ (U V : X), U ≤ V → carrier → carrier
  values_in_SIXTEEN : ∀ (x : X), True
import Imscribing.Paraconsistent.SpatialAxesTrilattice

open Reg16_3

theorem test_engagr : ∀ x : Reg16_3, (engagr x).smallT = true ∧ (engagr x).smallF = true := by
  decide

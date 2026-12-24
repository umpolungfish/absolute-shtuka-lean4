import Imscribing.Paraconsistent.SpatialAxesTrilattice
import Imscribing.Paraconsistent.Belnap

open Reg16_3

theorem test_b_core (x : Reg16_3) :
    (engagr x).smallT = true ∧ (engagr x).smallF = true := by
  simp [engagr, smallT, smallF, Reg16_3.mk, Reg16_3.bigT, Reg16_3.bigF]
  <;> decide
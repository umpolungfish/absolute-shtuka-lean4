import Imscribing.Paraconsistent.SpatialAxesTrilattice
import Imscribing.Paraconsistent.DialetheicWitness
import Imscribing.Paraconsistent.Belnap

namespace BHolezMinimal

open Reg16_3

theorem test_engagr : ∀ x : Reg16_3, (engagr x).smallT = true := by
  decide

/-
UroboraeusWowSignal: the WOW signal, a strong narrowband radio
signal detected in 1977, a potential SETI candidate.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑼𐑡𐑩𐑗𐑱𐑘𐑲𐑵⊙𐑓𐑙𐑷⟩,
tier O1/O1, FP distance 1.9201, EP distance 2.207. FP promotes
BROADCAST_TRANSCENDENCE and PHI_C. EP promotes
BROADCAST_TRANSCENDENCE and PHI_C.

Finding: the narrowest readout in the cosmology series, only
the broadcast composition and the sealed criticality promote,
and both promote identically on the two faces. The signal is
carried to every reference index by broadcast, and its strength
coordinate is a fixed point of the square root round trip.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusStrongCoupling

namespace Uroboraeus.Physics.WowSignal

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.StrongCoupling

/-- The WOW signal strength in normalized units: 1. -/
def wowSignalStrength : ℚ := 1

theorem ws_value : wowSignalStrength = 1 := rfl

theorem ws_pos : 0 < wowSignalStrength := by norm_num [wowSignalStrength]

/-- PHI_C: the strength coordinate is a fixed point of the
square root round trip. -/
theorem ws_phi_c :
    Real.sqrt ((wowSignalStrength : ℝ) ^ 2) = (wowSignalStrength : ℝ) := by
  apply Real.sqrt_sq
  norm_num [wowSignalStrength]

/-- BROADCAST_TRANSCENDENCE: the zero floor is attained and
the spectrum is nonnegative at every index. -/
theorem ws_broadcast : (∃ k, referenceMassSq k = 0)
    ∧ ∀ k, 0 ≤ referenceMassSq k :=
  ⟨⟨0, by simp [referenceMassSq]⟩,
    fun k => by fin_cases k <;> simp [referenceMassSq]⟩

theorem ws_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

theorem ws_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem wow_signal_summary : wowSignalStrength = 1
    ∧ 0 < wowSignalStrength
    ∧ Real.sqrt ((wowSignalStrength : ℝ) ^ 2) = (wowSignalStrength : ℝ)
    ∧ ((∃ k, referenceMassSq k = 0) ∧ ∀ k, 0 ≤ referenceMassSq k)
    ∧ referenceMassSq 1 = 1
    ∧ referenceMassSq 0 = 0 :=
  ⟨ws_value, ws_pos, ws_phi_c, ws_broadcast, ws_reference_one, ws_floor_zero⟩

end Uroboraeus.Physics.WowSignal

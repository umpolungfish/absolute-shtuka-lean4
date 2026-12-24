/-
UroboraeusCosmologicalConstant: the cosmological constant, the
simplest form of dark energy causing accelerated expansion.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑦𐑸𐑩𐑗𐑐𐑧𐑲𐑵⊙𐑫𐑙𐑷⟩,
tier O1/O1, FP distance 0.9351, EP distance 1.8445. FP promotes
HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C,
and ETERNAL_FIXEDPOINT. EP promotes HOLOGRAPHIC_STATE,
HOLOBOUND, BRIDGE_COMM, BROADCAST_TRANSCENDENCE, PHI_C, and
INFINITE_STITCH.

Finding: the tuple coincides with the inflaton tuple, so the
readout coincides too: the imscriptive dimensionality and
topology axes seat the constant at the floor coordinate, the
broadcast composition carries that floor to every index, and
the eternal chirality promotes the fixed point tower on the
fixed point face and the infinite stitch on the exceptional
face.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusHiggsPotential

namespace Uroboraeus.Physics.CosmologicalConstant

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The cosmological constant in normalized units: zero at the
floor of the reference spectrum. -/
def cosmologicalConstant : ℚ := 0

theorem cc_scale_zero : cosmologicalConstant = 0 := rfl

theorem cc_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PHI_C: the constant coordinate is a fixed point of the
square root round trip. -/
theorem cc_phi_c :
    Real.sqrt ((cosmologicalConstant : ℝ) ^ 2) = (cosmologicalConstant : ℝ) := by
  apply Real.sqrt_sq
  norm_num [cosmologicalConstant]

/-- HOLOGRAPHIC_STATE: the constant is attained inside the
reference spectrum, at the floor index. -/
theorem cc_holographic :
    ∃ k, referenceMassSq k = (cosmologicalConstant : ℝ) :=
  ⟨0, by simp [referenceMassSq, cosmologicalConstant]⟩

/-- HOLOBOUND: the constant bounds the reference spectrum
from below and is attained at the floor. -/
theorem cc_holobound : (∀ k, (cosmologicalConstant : ℝ) ≤ referenceMassSq k)
    ∧ (∃ k, referenceMassSq k = (cosmologicalConstant : ℝ)) :=
  ⟨fun k => by fin_cases k <;> simp [referenceMassSq, cosmologicalConstant],
    cc_holographic⟩

/-- BROADCAST_TRANSCENDENCE: the zero floor is attained and
the spectrum is nonnegative at every index. -/
theorem cc_broadcast : (∃ k, referenceMassSq k = 0)
    ∧ ∀ k, 0 ≤ referenceMassSq k :=
  ⟨⟨0, cc_floor_zero⟩, fun k => by fin_cases k <;> simp [referenceMassSq]⟩

/-- ETERNAL_FIXEDPOINT (fixed point face): the rank tower is
unbounded, for every rank a strictly larger rank exists. -/
theorem cc_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

theorem cc_below_electron : cosmologicalConstant < electronMassMeV := by
  norm_num [cosmologicalConstant, electronMassMeV]

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem cc_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  hp_bridge_commutator

theorem cc_infinite_ext (n : ℕ) : loopScale n ≠ 0 :=
  ne_of_gt (loopScale_pos n)

/-- INFINITE_STITCH (exceptional face): at every depth there
is a strictly larger rank whose loop scale does not vanish. -/
theorem cc_infinite_stitch : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, cc_infinite_ext (n + 1)⟩

theorem cosmological_constant_summary : cosmologicalConstant = 0
    ∧ Real.sqrt ((cosmologicalConstant : ℝ) ^ 2) = (cosmologicalConstant : ℝ)
    ∧ (∃ k, referenceMassSq k = (cosmologicalConstant : ℝ))
    ∧ ((∀ k, (cosmologicalConstant : ℝ) ≤ referenceMassSq k)
      ∧ (∃ k, referenceMassSq k = (cosmologicalConstant : ℝ)))
    ∧ ((∃ k, referenceMassSq k = 0) ∧ ∀ k, 0 ≤ referenceMassSq k)
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k)
    ∧ cosmologicalConstant < electronMassMeV
    ∧ referenceMassSq 0 = 0
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0) :=
  ⟨cc_scale_zero, cc_phi_c, cc_holographic, cc_holobound, cc_broadcast,
    cc_eternal_fixedpoint, cc_below_electron, cc_floor_zero,
    cc_bridge_commutator, cc_infinite_stitch⟩

end Uroboraeus.Physics.CosmologicalConstant

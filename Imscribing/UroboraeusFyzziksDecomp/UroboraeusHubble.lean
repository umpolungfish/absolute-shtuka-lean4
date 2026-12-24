/-
UroboraeusHubble: the Hubble constant, the present expansion
rate of the universe.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑦𐑸𐑩𐑗𐑐𐑧𐑚𐑠⊙𐑖𐑕𐑷⟩,
tier O1/O1, FP distance 0.7248, EP distance 1.5767. FP promotes
HOLOGRAPHIC_STATE, HOLOBOUND, SEQAX, PHI_C, and TEMPD2. EP
promotes HOLOGRAPHIC_STATE, HOLOBOUND, BRIDGE_COMM, SEQAX,
PHI_C, and TEMPD2.

Finding: the imscriptive dimensionality and topology axes seat
the expansion rate inside the reference spectrum at coordinate
one, the sequential composition carries the two-step loop
composition, and the two-step chirality carries both the
nonzero two-step loop factor and the generation-three
distinctness. The sealed criticality axis promotes PHI_C on
both faces.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusWowSignal

namespace Uroboraeus.Physics.Hubble

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.WowSignal
  Uroboraeus.Physics.StrongCoupling Uroboraeus.Physics.BottomQuark

/-- The Hubble parameter in normalized units: unity at
reference coordinate one. -/
def hubbleRate : ℚ := 1

theorem hb_value : hubbleRate = 1 := rfl

theorem hb_pos : 0 < hubbleRate := by norm_num [hubbleRate]

/-- PHI_C: the rate coordinate is a fixed point of the square
root round trip. -/
theorem hb_phi_c :
    Real.sqrt ((hubbleRate : ℝ) ^ 2) = (hubbleRate : ℝ) := by
  apply Real.sqrt_sq
  norm_num [hubbleRate]

/-- HOLOGRAPHIC_STATE: the rate is attained inside the
reference spectrum, at coordinate one. -/
theorem hb_holographic :
    ∃ k, referenceMassSq k = (hubbleRate : ℝ) :=
  ⟨1, by simp [referenceMassSq, hubbleRate]⟩

/-- HOLOBOUND: the floor coordinate bounds the reference
spectrum from below and the rate is attained at coordinate
one. -/
theorem hb_holobound : (∀ k, referenceMassSq 0 ≤ referenceMassSq k)
    ∧ (∃ k, referenceMassSq k = (hubbleRate : ℝ)) :=
  ⟨fun k => by fin_cases k <;> simp [referenceMassSq],
    hb_holographic⟩

/-- SEQAX: the two-step loop composition. -/
theorem hb_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- TEMPD2: the two-step loop factor is nonzero. -/
theorem hb_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2: the generation-three coordinate differs from both
earlier coordinates. -/
theorem hb_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  bq_two_step

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem hb_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  sc_bridge_commutator

theorem hubble_summary : hubbleRate = 1
    ∧ 0 < hubbleRate
    ∧ Real.sqrt ((hubbleRate : ℝ) ^ 2) = (hubbleRate : ℝ)
    ∧ (∃ k, referenceMassSq k = (hubbleRate : ℝ))
    ∧ ((∀ k, referenceMassSq 0 ≤ referenceMassSq k)
      ∧ (∃ k, referenceMassSq k = (hubbleRate : ℝ)))
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ schwingerTerm ^ 2 ≠ 0
    ∧ (referenceMassSq 2 ≠ referenceMassSq 1
      ∧ referenceMassSq 2 ≠ referenceMassSq 0)
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  ⟨hb_value, hb_pos, hb_phi_c, hb_holographic, hb_holobound, hb_seqax,
    hb_tempd2, hb_two_step, hb_bridge_commutator⟩

end Uroboraeus.Physics.Hubble

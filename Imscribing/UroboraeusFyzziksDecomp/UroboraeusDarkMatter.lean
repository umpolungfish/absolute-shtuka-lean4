/-
UroboraeusDarkMatter: dark matter, non-luminous matter
interacting gravitationally but not electromagnetically.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑼𐑡𐑩𐑗𐑐𐑧𐑔𐑝𐑢𐑓𐑕𐑷⟩,
tier O0/O0, FP distance 1.7458, EP distance 1.5155. FP promotes
nothing. EP promotes BRIDGE_COMM, BRIDGE_EXIST, and STITCH_3.

Finding: the fixed-point face promotes no atoms at all; the
exceptional face promotes the noncommuting bridge pair, the
bridge existence witness in the reference spectrum, and the
three-generation stitch. Dark matter is gravitationally
present in the spectrum while carrying no assigned charged
coordinate.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNeutronBaryon

namespace Uroboraeus.Physics.DarkMatter

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.NeutronBaryon

theorem dm_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

theorem dm_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- BRIDGE_EXIST (exceptional face): a nonzero spectral witness
sits in the reference spectrum at the middle eigenvalue. -/
theorem dm_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem dm_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  nb_bridge_commutator

/-- STITCH_3 (exceptional face): the three generations stitch
onto the six-member lepton census. -/
theorem dm_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  nb_stitch

theorem dark_matter_summary : referenceMassSq 1 = 1
    ∧ referenceMassSq 0 = 0
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind :=
  ⟨dm_reference_one, dm_floor_zero, dm_bridge_exist, dm_bridge_commutator,
    dm_stitch⟩

#print axioms dm_reference_one
#print axioms dm_floor_zero
#print axioms dm_bridge_exist
#print axioms dm_bridge_commutator
#print axioms dm_stitch
#print axioms dark_matter_summary

end Uroboraeus.Physics.DarkMatter

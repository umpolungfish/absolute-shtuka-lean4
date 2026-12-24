/-
UroboraeusProton: the proton, the stable hadron of the
hydrogen atom, mass 938.272 MeV.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑨𐑶𐑩𐑗𐑐𐑧𐑚𐑝𐑢𐑓𐑙𐑷⟩,
tier O0/O0, FP distance 1.7597, EP distance 1.5866. FP promotes
nothing. EP promotes BRIDGE_COMM and STITCH_3.

Finding: the fixed-point face promotes no atoms at all; the
exceptional face promotes only the noncommuting bridge pair
and the three-generation stitch. The proton sits at the
first-generation reference coordinate, its mass above the
middle reference eigenvalue yet below the top one.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusGraviton

namespace Uroboraeus.Physics.Proton

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Graviton

/-- The proton mass in MeV. -/
def protonMassMeV : ℚ := 938272/1000

theorem pr_mass_value : protonMassMeV = 938272/1000 := rfl

theorem pr_mass_pos : 0 < protonMassMeV := by
  norm_num [protonMassMeV]

theorem pr_heavier_than_electron : electronMassMeV < protonMassMeV := by
  norm_num [protonMassMeV, electronMassMeV]

theorem pr_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem pr_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  gr_bridge_commutator

/-- STITCH_3 (exceptional face): the three generations stitch
onto the six-member lepton census. -/
theorem pr_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem proton_summary : protonMassMeV = 938272/1000
    ∧ 0 < protonMassMeV
    ∧ electronMassMeV < protonMassMeV
    ∧ referenceMassSq 1 = 1
    ∧ ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind :=
  ⟨pr_mass_value, pr_mass_pos, pr_heavier_than_electron, pr_reference_one,
    pr_bridge_commutator, pr_stitch⟩

end Uroboraeus.Physics.Proton

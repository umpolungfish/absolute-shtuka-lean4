/-
UroboraeusDarkEnergy: dark energy, uniform energy density
filling all space, driving accelerated expansion.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑼𐑰𐑩𐑗𐑞𐑤𐑲𐑝⊙𐑓𐑕𐑷⟩,
tier O1/O1, FP distance 1.6969, EP distance 1.5797. FP promotes
PHI_C only. EP promotes STITCH_3 and PHI_C.

Finding: the sealed criticality axis promotes PHI_C on both
faces; the exceptional face adds the three-generation stitch.
The conjunctive composition and memoryless chirality axes
promote neither SEQAX nor TEMPD2. The uniform vacuum density
is normalized to the middle reference eigenvalue everywhere.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusDarkMatter

namespace Uroboraeus.Physics.DarkEnergy

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.DarkMatter

/-- The dark energy density in normalized units: one, the
middle reference eigenvalue, uniform everywhere. -/
def darkEnergyDensity : ℚ := 1

theorem de_density_value : darkEnergyDensity = 1 := rfl

/-- PHI_C: the density is a fixed point of the square root
round trip. -/
theorem de_phi_c : Real.sqrt ((darkEnergyDensity : ℝ) ^ 2) = (darkEnergyDensity : ℝ) := by
  apply Real.sqrt_sq
  norm_num [darkEnergyDensity]

theorem de_density_eq_reference :
    (darkEnergyDensity : ℝ) = referenceMassSq 1 := by
  simp [darkEnergyDensity, referenceMassSq]

theorem de_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

theorem de_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- STITCH_3 (exceptional face): the three generations stitch
onto the six-member lepton census. -/
theorem de_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  dm_stitch

theorem dark_energy_summary : darkEnergyDensity = 1
    ∧ Real.sqrt ((darkEnergyDensity : ℝ) ^ 2) = (darkEnergyDensity : ℝ)
    ∧ (darkEnergyDensity : ℝ) = referenceMassSq 1
    ∧ referenceMassSq 1 = 1
    ∧ referenceMassSq 0 = 0
    ∧ 3 * generationLeptons = Fintype.card LeptonKind :=
  ⟨de_density_value, de_phi_c, de_density_eq_reference, de_reference_one,
    de_floor_zero, de_stitch⟩

#print axioms de_density_value
#print axioms de_phi_c
#print axioms de_density_eq_reference
#print axioms de_reference_one
#print axioms de_floor_zero
#print axioms de_stitch
#print axioms dark_energy_summary

end Uroboraeus.Physics.DarkEnergy

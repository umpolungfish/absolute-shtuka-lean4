/-
# BCS Superconductivity

Native Lean incarnation of the CLINK decomposition of catalog entry
`bcs_superconductivity`, obtained with
`clink_decompose(entry="bcs_superconductivity", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑛𐑶𐑩𐑗𐑞𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩
wedge dimensionality, box product topology, supervenience coupling,
asymmetric parity, thermal fidelity, fast kinetics, local scope,
conjunctive composition, subcritical self-modeling, memoryless chirality,
one to one stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 1.9958 from CL8NK (FP), distance 1.7495 from CL9NK (EP).

Finding: on the FP face no atom is promoted. On the EP face PRIME_POINT
and STITCH_3 are promoted. The common lemmas `bcs_value`, `bcs_pos`,
`bcs_floor_zero`, and `bcs_reference_one` hold independently of either
face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQuantumSpinLiquid

namespace Uroboraeus.Physics.BcsSuperconductivity

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of BCS superconductivity, normalised to one. -/
def bcsScale : ℚ := 1

theorem bcs_value : bcsScale = 1 := rfl

theorem bcs_pos : 0 < bcsScale := by norm_num [bcsScale]

theorem bcs_floor_zero : (0 : ℚ) < bcsScale := bcs_pos

theorem bcs_reference_one : referenceMassSq 1 = (bcsScale : ℝ) := by
  simp [referenceMassSq, bcsScale]

/-- PRIME_POINT expressed for BCS superconductivity: the reference masses
form a genuine triple of distinct generation values whose Vandermonde
determinant does not vanish. -/
theorem bcs_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 expressed for BCS superconductivity: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem bcs_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for BCS superconductivity: the scale is one
and positive, the floor bound holds, the EP promoted atoms PRIME_POINT
and STITCH_3 hold, and the reference mass is realised at generation one.
Six conjuncts. -/
theorem bcs_superconductivity_summary :
    bcsScale = 1 ∧ 0 < bcsScale ∧ (0 : ℚ) < bcsScale ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (bcsScale : ℝ) :=
  ⟨bcs_value, bcs_pos, bcs_floor_zero, bcs_prime_point, bcs_stitch_3,
    bcs_reference_one⟩

#print axioms bcs_superconductivity_summary

end Uroboraeus.Physics.BcsSuperconductivity

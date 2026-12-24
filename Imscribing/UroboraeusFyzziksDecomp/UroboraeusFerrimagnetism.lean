import Imscribing.UroboraeusFyzziksDecomp.UroboraeusAntiferromagnetism

/-!
# Ferrimagnetism

Decomposition of the catalog entry `ferrimagnetism`, the unequal
antiparallel alignment of magnetic moments leaving a net magnetization.

Tuple `⟨𐑛𐑡𐑩𐑗𐑱𐑤𐑔𐑝⊙𐑒𐑳𐑷⟩`: wedge dimensionality, network
topology, supervenience coupling, asymmetric parity, classical fidelity,
moderate kinetics, mesoscale scope, conjunctive composition, critical
self-modeling, one-step chirality, many heterogeneous stoichiometry,
trivial winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 1.9529
from CL8NK and 1.4226 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `PHI_C`; on the CL9NK face the
promoted atoms are `PRIME_POINT`, `BRIDGE_EXIST`, `STITCH_3`, `PHI_C` and
`MOAT_BRIDGE_TYPE`. The critical square-root fixed point occurs on both
faces; the exceptional face adds the prime point of the reference
spectrum, a nonzero bridge witness, the three-generation stitch, and the
moat bridge type separating the dispersive interval from the lattice
interval. Together with the common scale lemmas `fim_value`, `fim_pos`,
`fim_floor_zero` and `fim_reference_one`.
-/

namespace Uroboraeus.Physics.Ferrimagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic ferrimagnetic scale in normalized units. -/
def ferriScale : ℚ := 1

theorem fim_value : ferriScale = 1 := rfl

theorem fim_pos : (0 : ℚ) < ferriScale := by norm_num [ferriScale]

theorem fim_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem fim_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PHI_C (both faces): the critical gate squared returns the
scale itself under the square root. -/
theorem fim_phi_c :
    Real.sqrt ((ferriScale : ℝ) ^ 2) = (ferriScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [ferriScale]

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem fim_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge witness exists
at the reference point. -/
theorem fim_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem fim_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (exceptional face): a bridge point separates
the dispersive interval from the lattice interval. -/
theorem fim_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Summary of the ferrimagnetism decomposition. -/
theorem ferrimagnetism_summary :
    ferriScale = 1 ∧ (0 : ℚ) < ferriScale ∧
    Real.sqrt ((ferriScale : ℝ) ^ 2) = (ferriScale : ℝ) ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨fim_value, fim_pos, fim_phi_c, fim_floor_zero, fim_prime_point,
    fim_bridge_exist, fim_stitch_3, fim_moat_bridge_type,
    fim_reference_one⟩

#print axioms ferrimagnetism_summary

end Uroboraeus.Physics.Ferrimagnetism

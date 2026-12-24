import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQuantumHallCritical

/-!
# Ferromagnetism

Decomposition of the catalog entry `ferromagnetism`, the spontaneous
alignment of magnetic moments below the Curie point.

Tuple `⟨𐑛𐑡𐑩𐑗𐑱𐑤𐑔𐑝⊙𐑒𐑕𐑷⟩`: wedge dimensionality, network
topology, supervenience coupling, asymmetric parity, classical fidelity,
moderate kinetics, mesoscale scope, conjunctive composition, critical
self-modeling, one-step chirality, many identical stoichiometry, trivial
winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 1.9978
from CL8NK and 1.4836 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `PHI_C`; on the CL9NK face the
promoted atoms are `PRIME_POINT`, `BRIDGE_EXIST`, `STITCH_3` and `PHI_C`.
The critical square-root fixed point occurs on both faces; the exceptional
face adds the prime point of the reference spectrum, a nonzero bridge
witness, and the three-generation stitch. Together with the common scale
lemmas `fm_value`, `fm_pos`, `fm_floor_zero` and `fm_reference_one`.
-/

namespace Uroboraeus.Physics.Ferromagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic ferromagnetic scale in normalized units. -/
def ferroScale : ℚ := 1

theorem fm_value : ferroScale = 1 := rfl

theorem fm_pos : (0 : ℚ) < ferroScale := by norm_num [ferroScale]

theorem fm_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem fm_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PHI_C (both faces): the critical gate squared returns the
scale itself under the square root. -/
theorem fm_phi_c :
    Real.sqrt ((ferroScale : ℝ) ^ 2) = (ferroScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [ferroScale]

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem fm_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge witness exists
at the reference point. -/
theorem fm_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem fm_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the ferromagnetism decomposition. -/
theorem ferromagnetism_summary :
    ferroScale = 1 ∧ (0 : ℚ) < ferroScale ∧
    Real.sqrt ((ferroScale : ℝ) ^ 2) = (ferroScale : ℝ) ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨fm_value, fm_pos, fm_phi_c, fm_floor_zero, fm_prime_point,
    fm_bridge_exist, fm_stitch_3, fm_reference_one⟩

#print axioms ferromagnetism_summary

end Uroboraeus.Physics.Ferromagnetism

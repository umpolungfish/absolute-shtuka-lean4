import Imscribing.UroboraeusFyzziksDecomp.UroboraeusFerromagnetism

/-!
# Antiferromagnetism

Decomposition of the catalog entry `antiferromagnetism`, the
antiparallel alignment of neighboring magnetic moments below the Neel
temperature.

Tuple `⟨𐑛𐑡𐑩𐑗𐑱𐑤𐑚𐑝⊙𐑒𐑕𐑷⟩`: wedge dimensionality, network
topology, supervenience coupling, asymmetric parity, classical fidelity,
moderate kinetics, local scope, conjunctive composition, critical
self-modeling, one-step chirality, many identical stoichiometry, trivial
winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 2.0386
from CL8NK and 1.5381 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `PHI_C`; on the CL9NK face the
promoted atoms are `PRIME_POINT`, `STITCH_3` and `PHI_C`. The critical
square-root fixed point occurs on both faces; the exceptional face adds
the prime point of the reference spectrum and the three-generation
stitch. Together with the common scale lemmas `afm_value`, `afm_pos`,
`afm_floor_zero` and `afm_reference_one`.
-/

namespace Uroboraeus.Physics.Antiferromagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic antiferromagnetic scale in normalized units. -/
def antiferroScale : ℚ := 1

theorem afm_value : antiferroScale = 1 := rfl

theorem afm_pos : (0 : ℚ) < antiferroScale := by norm_num [antiferroScale]

theorem afm_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem afm_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PHI_C (both faces): the critical gate squared returns the
scale itself under the square root. -/
theorem afm_phi_c :
    Real.sqrt ((antiferroScale : ℝ) ^ 2) = (antiferroScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [antiferroScale]

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem afm_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem afm_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the antiferromagnetism decomposition. -/
theorem antiferromagnetism_summary :
    antiferroScale = 1 ∧ (0 : ℚ) < antiferroScale ∧
    Real.sqrt ((antiferroScale : ℝ) ^ 2) = (antiferroScale : ℝ) ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨afm_value, afm_pos, afm_phi_c, afm_floor_zero, afm_prime_point,
    afm_stitch_3, afm_reference_one⟩

#print axioms antiferromagnetism_summary

end Uroboraeus.Physics.Antiferromagnetism

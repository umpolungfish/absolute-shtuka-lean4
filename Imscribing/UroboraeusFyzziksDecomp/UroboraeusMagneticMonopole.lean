import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPulsarRadio

/-!
# Magnetic monopole

Decomposition of the catalog entry `magnetic_monopole`, the hypothetical
isolated magnetic charge whose existence would explain the quantization of
electric charge through the Dirac condition.

Tuple `⟨𐑼𐑶𐑩𐑗𐑱𐑘𐑲𐑝⊙𐑓𐑙𐑷⟩`: triangle dimensionality, box product topology,
supervenience coupling, asymmetric parity, classical fidelity, fast
kinetics, maximal scope, conjunctive composition, critical self-modeling,
memoryless chirality, one to one stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 1.8972 from
CL8NK and 1.9578 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `PHI_C`; on the CL9NK face the
promoted atoms are `STITCH_3` and `PHI_C`. The critical square-root fixed
point occurs on both faces; the exceptional face adds the threefold
generation stitch. Together with the common scale lemmas `mm_value`,
`mm_pos`, `mm_floor_zero` and `mm_reference_one`.
-/

namespace Uroboraeus.Physics.MagneticMonopole

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic monopole scale in normalized units. -/
def monopoleScale : ℚ := 1

theorem mm_value : monopoleScale = 1 := rfl

theorem mm_pos : (0 : ℚ) < monopoleScale := by norm_num [monopoleScale]

theorem mm_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem mm_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PHI_C (both faces): the critical gate squared returns the
scale itself under the square root. -/
theorem mm_phi_c :
    Real.sqrt ((monopoleScale : ℝ) ^ 2) = (monopoleScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [monopoleScale]

/-- STITCH_3 (exceptional face): three generations counted against
the lepton kind cardinality. -/
theorem mm_stitch_3 : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the magnetic monopole decomposition. -/
theorem magnetic_monopole_summary :
    monopoleScale = 1 ∧ (0 : ℚ) < monopoleScale ∧
    Real.sqrt ((monopoleScale : ℝ) ^ 2) = (monopoleScale : ℝ) ∧
    referenceMassSq 0 = 0 ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = 1 :=
  ⟨mm_value, mm_pos, mm_phi_c, mm_floor_zero, mm_stitch_3,
    mm_reference_one⟩

#print axioms magnetic_monopole_summary

end Uroboraeus.Physics.MagneticMonopole

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusParamagnetism

/-!
# Diamagnetism

Decomposition of the catalog entry `diamagnetism`, the weak repulsion of
induced moments opposing an applied field.

Tuple `⟨𐑛𐑡𐑩𐑗𐑱𐑘𐑚𐑝𐑢𐑓𐑕𐑷⟩`: wedge dimensionality, network
topology, supervenience coupling, asymmetric parity, classical fidelity,
fast kinetics, local scope, conjunctive composition, subcritical
self-modeling, memoryless chirality, many identical stoichiometry,
trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 2.2137
from CL8NK and 1.7966 from CL9NK.

## Finding

On the CL8NK face no atom is promoted; on the CL9NK face the promoted
atoms are `PRIME_POINT` and `STITCH_3`. The exceptional face adds the
prime point of the reference spectrum and the three-generation stitch,
while the foundational face carries only the common scale lemmas.
Together with `dma_value`, `dma_pos`, `dma_floor_zero` and
`dma_reference_one`.
-/

namespace Uroboraeus.Physics.Diamagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic diamagnetic scale in normalized units. -/
def diaScale : ℚ := 1

theorem dma_value : diaScale = 1 := rfl

theorem dma_pos : (0 : ℚ) < diaScale := by norm_num [diaScale]

theorem dma_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem dma_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem dma_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem dma_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the diamagnetism decomposition. -/
theorem diamagnetism_summary :
    diaScale = 1 ∧ (0 : ℚ) < diaScale ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨dma_value, dma_pos, dma_floor_zero, dma_prime_point, dma_stitch_3,
    dma_reference_one⟩

#print axioms diamagnetism_summary

end Uroboraeus.Physics.Diamagnetism

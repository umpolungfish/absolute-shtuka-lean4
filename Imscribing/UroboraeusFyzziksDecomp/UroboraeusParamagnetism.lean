import Imscribing.UroboraeusFyzziksDecomp.UroboraeusFerrimagnetism

/-!
# Paramagnetism

Decomposition of the catalog entry `paramagnetism`, the induced
alignment of magnetic moments by an applied field with no spontaneous
order.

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
Together with `pmag_value`, `pmag_pos`, `pmag_floor_zero` and
`pmag_reference_one`.
-/

namespace Uroboraeus.Physics.Paramagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic paramagnetic scale in normalized units. -/
def paraScale : ℚ := 1

theorem pmag_value : paraScale = 1 := rfl

theorem pmag_pos : (0 : ℚ) < paraScale := by norm_num [paraScale]

theorem pmag_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem pmag_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem pmag_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem pmag_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the paramagnetism decomposition. -/
theorem paramagnetism_summary :
    paraScale = 1 ∧ (0 : ℚ) < paraScale ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨pmag_value, pmag_pos, pmag_floor_zero, pmag_prime_point, pmag_stitch_3,
    pmag_reference_one⟩

#print axioms paramagnetism_summary

end Uroboraeus.Physics.Paramagnetism

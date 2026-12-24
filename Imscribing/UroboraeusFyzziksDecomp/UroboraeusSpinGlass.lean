import Imscribing.UroboraeusFyzziksDecomp.UroboraeusDiamagnetism

/-!
# Spin Glass

Decomposition of the catalog entry `spin_glass`, the frozen disordered
magnetic phase in which competing interactions frustrate alignment.

Tuple `⟨𐑛𐑡𐑩𐑗𐑱𐑧𐑚𐑝𐑣𐑖𐑕𐑷⟩`: wedge dimensionality, network
topology, supervenience coupling, asymmetric parity, classical fidelity,
slow kinetics, local scope, conjunctive composition, supercritical
self-modeling, two-step chirality, many identical stoichiometry, trivial
winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.9889
from CL8NK and 1.4313 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `TEMPD2`; on the CL9NK face the
promoted atoms are `PRIME_POINT`, `STITCH_3` and `TEMPD2`. The
nonvanishing two-step loop factor occurs on both faces; the exceptional
face adds the prime point of the reference spectrum and the
three-generation stitch. Together with the common scale lemmas
`sg_value`, `sg_pos`, `sg_floor_zero` and `sg_reference_one`.
-/

namespace Uroboraeus.Physics.SpinGlass

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic spin glass scale in normalized units. -/
def spinGlassScale : ℚ := 1

theorem sg_value : spinGlassScale = 1 := rfl

theorem sg_pos : (0 : ℚ) < spinGlassScale := by norm_num [spinGlassScale]

theorem sg_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem sg_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- TEMPD2 (both faces): the two-step loop factor does not vanish. -/
theorem sg_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- PRIME_POINT (exceptional face): the reference spectrum has a
nonvanishing Vandermonde and distinct successive values. -/
theorem sg_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 (exceptional face): the three generations account for
the lepton kinds. -/
theorem sg_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the spin glass decomposition. -/
theorem spin_glass_summary :
    spinGlassScale = 1 ∧ (0 : ℚ) < spinGlassScale ∧
    schwingerTerm ^ 2 ≠ 0 ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨sg_value, sg_pos, sg_tempd2, sg_floor_zero, sg_prime_point,
    sg_stitch_3, sg_reference_one⟩

#print axioms spin_glass_summary

end Uroboraeus.Physics.SpinGlass

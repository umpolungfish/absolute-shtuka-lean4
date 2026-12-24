import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMeetHeBiGa

/-!
# UroboraeusFyzziksDecomp: helium bismuth gallium diamond meet

Decomposition of the catalog entry `meet_he_bi_ga_di`
(the meet of helium_superfluid, bismuth_unusual,
gallium_unusual, and diamond_unusual).

The tuple ⟨𐑛𐑡𐑩𐑗𐑞𐑘𐑚𐑝𐑢𐑓𐑕𐑷⟩ carries point
dimensionality, network topology, supervenience coupling,
asymmetric parity, thermal fidelity, frozen-disorder
kinetics, local scope, conjunctive composition, subcritical
criticality, memoryless chirality, many identical
stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 2.0949, EP distance 1.648.

Finding: the fixed-point face promotes nothing, so only the
scale value, its positivity, and the floor point hold. The
exceptional face promotes the prime point and the threefold
stitch: the reference mass Vandermonde does not vanish with
all three reference points distinct, and the three generations
close the census. The subcritical gate withholds the sealed
critical gate on both faces.
-/

namespace Uroboraeus.Physics.MeetHeBiGaDi

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The helium bismuth gallium diamond meet scale in
normalized units: unity, the meet point at reference
coordinate one. -/
def meetHeBiGaDiScale : ℚ := 1

theorem hbgd_value : meetHeBiGaDiScale = 1 := rfl

theorem hbgd_pos : (0 : ℚ) < meetHeBiGaDiScale := by
  norm_num [meetHeBiGaDiScale]

theorem hbgd_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem hbgd_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference mass point
is nondegenerate, all three reference points distinct. -/
theorem hbgd_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 (exceptional face): three generations close the
lepton census. -/
theorem hbgd_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem meet_he_bi_ga_di_summary : meetHeBiGaDiScale = 1
    ∧ (0 : ℚ) < meetHeBiGaDiScale
    ∧ referenceMassSq 0 = 0
    ∧ (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ referenceMassSq 1 = 1 :=
  ⟨hbgd_value, hbgd_pos, hbgd_floor_zero, hbgd_prime_point,
    hbgd_stitch, hbgd_reference_one⟩

#print axioms meet_he_bi_ga_di_summary

end Uroboraeus.Physics.MeetHeBiGaDi

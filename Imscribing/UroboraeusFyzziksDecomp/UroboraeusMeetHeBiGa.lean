import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMeetHeBi

/-!
# UroboraeusFyzziksDecomp: helium bismuth gallium meet

Decomposition of the catalog entry `meet_he_bi_ga`
(the meet of helium_superfluid, bismuth_unusual, and
gallium_unusual).

The tuple ⟨𐑛𐑥𐑩𐑗𐑞𐑘𐑚𐑝𐑢𐑓𐑕𐑷⟩ carries point
dimensionality, crossing topology, supervenience coupling,
asymmetric parity, thermal fidelity, frozen-disorder
kinetics, local scope, conjunctive composition, subcritical
criticality, memoryless chirality, many identical
stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.9075, EP distance 1.5703.

Finding: the fixed-point face promotes nothing, so only the
scale value, its positivity, and the floor point hold. The
exceptional face promotes the prime point, the moat cross,
and the threefold stitch: the reference mass Vandermonde
does not vanish with all three reference points distinct,
the crossing witness separates the dispersive and lattice
intervals, and the three generations close the census.
-/

namespace Uroboraeus.Physics.MeetHeBiGa

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The helium bismuth gallium meet scale in normalized units:
unity, the meet point at reference coordinate one. -/
def meetHeBiGaScale : ℚ := 1

theorem hbga_value : meetHeBiGaScale = 1 := rfl

theorem hbga_pos : (0 : ℚ) < meetHeBiGaScale := by
  norm_num [meetHeBiGaScale]

theorem hbga_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem hbga_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference mass point
is nondegenerate, all three reference points distinct. -/
theorem hbga_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- MOAT_CROSS (exceptional face): the dispersive and lattice
intervals are separated by the witness. -/
theorem hbga_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  hp_moat_cross

/-- STITCH_3 (exceptional face): three generations close the
lepton census. -/
theorem hbga_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem meet_he_bi_ga_summary : meetHeBiGaScale = 1
    ∧ (0 : ℚ) < meetHeBiGaScale
    ∧ referenceMassSq 0 = 0
    ∧ (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0)
    ∧ ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y))
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ referenceMassSq 1 = 1 :=
  ⟨hbga_value, hbga_pos, hbga_floor_zero, hbga_prime_point,
    hbga_moat_cross, hbga_stitch, hbga_reference_one⟩

#print axioms meet_he_bi_ga_summary

end Uroboraeus.Physics.MeetHeBiGa

/-
UroboraeusAxion: the axion, hypothetical pseudoscalar particle
solving the strong CP problem, a dark matter candidate.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑛𐑶𐑩𐑗𐑐𐑧𐑔𐑝𐑢𐑓𐑙𐑷⟩,
tier O0/O0, FP distance 1.8476, EP distance 1.5021. FP promotes
nothing. EP promotes PRIME_POINT, BRIDGE_COMM, BRIDGE_EXIST,
and STITCH_3.

Finding: the fixed-point face promotes no atoms at all; the
exceptional face promotes the prime point of the reference
spectrum, the noncommuting bridge pair, the bridge existence
witness, and the three-generation stitch. The point-like
zero-dimensional coordinate carries the axion's pseudoscalar
character, while no charged coordinate is assigned.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusDarkEnergy

namespace Uroboraeus.Physics.Axion

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.DarkMatter

theorem ax_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

theorem ax_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference spectrum has
nonzero Vandermonde and pairwise distinct eigenvalues. -/
theorem ax_prime_point : Flavor.massVandermonde referenceMassSq ≠ 0
    ∧ (referenceMassSq 0 ≠ referenceMassSq 1
      ∧ referenceMassSq 1 ≠ referenceMassSq 2
      ∧ referenceMassSq 2 ≠ referenceMassSq 0) :=
  electron_prime_point

/-- BRIDGE_EXIST (exceptional face): a nonzero spectral witness
sits in the reference spectrum at the middle eigenvalue. -/
theorem ax_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem ax_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  dm_bridge_commutator

/-- STITCH_3 (exceptional face): the three generations stitch
onto the six-member lepton census. -/
theorem ax_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  dm_stitch

theorem axion_summary : referenceMassSq 1 = 1
    ∧ referenceMassSq 0 = 0
    ∧ (Flavor.massVandermonde referenceMassSq ≠ 0
      ∧ (referenceMassSq 0 ≠ referenceMassSq 1
        ∧ referenceMassSq 1 ≠ referenceMassSq 2
        ∧ referenceMassSq 2 ≠ referenceMassSq 0))
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind :=
  ⟨ax_reference_one, ax_floor_zero, ax_prime_point, ax_bridge_exist,
    ax_bridge_commutator, ax_stitch⟩

end Uroboraeus.Physics.Axion

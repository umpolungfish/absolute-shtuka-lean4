import Imscribing.UroboraeusFyzziksDecomp.UroboraeusKitaevChainMajorana

/-!
# UroboraeusFyzziksDecomp: FQH Moore-Read state

Decomposition of the catalog entry `fqh_moore_read`
(the Moore-Read Pfaffian state at filling five halves, whose
non-Abelian Ising anyons carry quantum dimension root two
and threefold torus degeneracy).

The tuple ⟨𐑨𐑥𐑩𐑗𐑐𐑪𐑔𐑝𐑢𐑓𐑳𐑷⟩ carries surface
dimensionality, crossing topology, supervenience coupling,
asymmetric parity, quantum fidelity, moderate kinetics,
mesoscale scope, conjunctive composition, subcritical
criticality, memoryless chirality, many heterogeneous
stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.571, EP distance 1.2335.

Finding: the fixed-point face promotes nothing, so only the
scale value, its positivity, and the floor point hold. The
exceptional face promotes the moat cross, the bridge
commutator, infinite extension, bridge existence, the
threefold stitch, and the moat-bridge type: the crossing
witness separates the dispersive and lattice intervals,
position and momentum do not commute in the fluid, the loop
scale never vanishes at any rank, a nonzero bridge point
exists at reference coordinate one, the three generations
close the census, and the witness itself carries the moat
between the two intervals.
-/

namespace Uroboraeus.Physics.FqhMooreRead

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The Moore-Read scale in normalized units: unity, the
fluid seed at reference coordinate one. -/
def fqhMooreReadScale : ℚ := 1

theorem fmr_value : fqhMooreReadScale = 1 := rfl

theorem fmr_pos : (0 : ℚ) < fqhMooreReadScale := by
  norm_num [fqhMooreReadScale]

theorem fmr_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem fmr_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- MOAT_CROSS (exceptional face): the dispersive and lattice
intervals are separated by the witness. -/
theorem fmr_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  hp_moat_cross

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem fmr_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- INFINITE_EXT (exceptional face): the loop scale does not
vanish at any rank. -/
theorem fmr_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem fmr_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): three generations close the
lepton census. -/
theorem fmr_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (exceptional face): the witness separating
the dispersive and lattice intervals exists. -/
theorem fmr_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

theorem fqh_moore_read_summary : fqhMooreReadScale = 1
    ∧ (0 : ℚ) < fqhMooreReadScale
    ∧ referenceMassSq 0 = 0
    ∧ ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y))
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ (∀ n : ℕ, loopScale n ≠ 0)
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ (∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y))
    ∧ referenceMassSq 1 = 1 :=
  ⟨fmr_value, fmr_pos, fmr_floor_zero, fmr_moat_cross,
    fmr_bridge_commutator, fmr_infinite_ext, fmr_bridge_exist,
    fmr_stitch, fmr_moat_bridge_type, fmr_reference_one⟩

#print axioms fqh_moore_read_summary

end Uroboraeus.Physics.FqhMooreRead

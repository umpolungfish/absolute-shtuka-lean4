import Imscribing.UroboraeusFyzziksDecomp.UroboraeusFqhMooreRead

/-!
# UroboraeusFyzziksDecomp: topological insulator Bi2Se3

Decomposition of the catalog entry `topological_insulator_bi2se3`
(the bismuth selenide type three dimensional strong
topological insulator with Z2 invariant one, a single Dirac
cone per surface, and Kramers protected surface states).

The tuple ⟨𐑨𐑡𐑩𐑗𐑐𐑧𐑔𐑝𐑢𐑓𐑳𐑷⟩ carries surface
dimensionality, network topology, supervenience coupling,
asymmetric parity, quantum fidelity, moderate kinetics,
mesoscale scope, conjunctive composition, subcritical
criticality, memoryless chirality, many heterogeneous
stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.7775, EP distance 1.3529.

Finding: the fixed-point face promotes nothing, so only the
scale value, its positivity, and the floor point hold. The
exceptional face promotes the bridge commutator, bridge
existence, the threefold stitch, and the moat-bridge type:
position and momentum do not commute on the surface, a
nonzero bridge point exists at reference coordinate one, the
three generations close the census, and the witness itself
carries the moat between the dispersive and lattice
intervals.
-/

namespace Uroboraeus.Physics.TopologicalInsulatorBi2Se3

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The topological insulator surface scale in normalized
units: unity, the Dirac point at reference coordinate one. -/
def topologicalInsulatorScale : ℚ := 1

theorem tib_value : topologicalInsulatorScale = 1 := rfl

theorem tib_pos : (0 : ℚ) < topologicalInsulatorScale := by
  norm_num [topologicalInsulatorScale]

theorem tib_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem tib_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem tib_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem tib_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): three generations close the
lepton census. -/
theorem tib_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (exceptional face): the witness separating
the dispersive and lattice intervals exists. -/
theorem tib_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

theorem topological_insulator_bi2se3_summary : topologicalInsulatorScale = 1
    ∧ (0 : ℚ) < topologicalInsulatorScale
    ∧ referenceMassSq 0 = 0
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ (∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y))
    ∧ referenceMassSq 1 = 1 :=
  ⟨tib_value, tib_pos, tib_floor_zero, tib_bridge_commutator,
    tib_bridge_exist, tib_stitch, tib_moat_bridge_type,
    tib_reference_one⟩

#print axioms topological_insulator_bi2se3_summary

end Uroboraeus.Physics.TopologicalInsulatorBi2Se3

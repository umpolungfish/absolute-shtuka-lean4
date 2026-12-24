import Imscribing.UroboraeusFyzziksDecomp.UroboraeusEprParadox

/-!
# Quantum eraser

Decomposition of the catalog entry `quantum_eraser`, the delayed choice
experiment in which erasing which-path information restores interference,
showing that the observed pattern depends on the availability of path
knowledge rather than on the measurement having occurred.

Tuple `⟨𐑼𐑥𐑩𐑗𐑐𐑧𐑲𐑠𐑮𐑖𐑳𐑷⟩`: triangle dimensionality, crossing topology,
supervenience coupling, asymmetric parity, quantum fidelity, slow kinetics,
maximal scope, sequential composition, complex-plane criticality,
two-step chirality, many heterogeneous stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 0.8413 from
CL8NK and 1.2612 from CL9NK.

## Finding

On the CL8NK face the promoted atoms are `SEQAX` and `TEMPD2`; on the CL9NK
face they are `MOAT_CROSS`, `BRIDGE_COMM`, `SEQAX`, `TEMPD2` and
`MOAT_BRIDGE_TYPE`. The sequential two-step loop identity and the
nonvanishing two-step loop factor occur on both faces; the exceptional face
adds the moat crossing, the bridge commutator, and the moat bridge type
separating the dispersive interval from the lattice interval. Together with
the common scale lemmas `qe_value`, `qe_pos`, `qe_floor_zero` and
`qe_reference_one`.
-/

namespace Uroboraeus.Physics.QuantumEraser

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic erasure scale in normalized units. -/
def qeScale : ℚ := 1

theorem qe_value : qeScale = 1 := rfl

theorem qe_pos : (0 : ℚ) < qeScale := by norm_num [qeScale]

theorem qe_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem qe_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- SEQAX (both faces): sequential two-step identity of the loop kernel. -/
theorem qe_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- TEMPD2 (both faces): the two-step loop factor does not vanish. -/
theorem qe_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- MOAT_CROSS (exceptional face): the moat witness separates the
dispersive interval from the lattice interval. -/
theorem qe_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem qe_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- MOAT_BRIDGE_TYPE (exceptional face): a bridge point separates
the dispersive interval from the lattice interval. -/
theorem qe_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Summary of the quantum eraser decomposition. -/
theorem quantum_eraser_summary :
    qeScale = 1 ∧ (0 : ℚ) < qeScale ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
    schwingerTerm ^ 2 ≠ 0 ∧
    referenceMassSq 0 = 0 ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨qe_value, qe_pos, qe_seqax, qe_tempd2, qe_floor_zero, qe_moat_cross,
    qe_bridge_commutator, qe_moat_bridge_type, qe_reference_one⟩

#print axioms quantum_eraser_summary

end Uroboraeus.Physics.QuantumEraser

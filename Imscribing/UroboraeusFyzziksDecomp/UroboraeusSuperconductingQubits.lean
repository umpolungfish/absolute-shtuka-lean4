/-
# Superconducting Qubits

Native Lean incarnation of the CLINK decomposition of catalog entry
`superconducting_qubits`, obtained with
`clink_decompose(entry="superconducting_qubits", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑛𐑡𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩
wedge dimensionality, network topology, supervenience coupling,
asymmetric parity, quantum fidelity, fast kinetics, local scope,
conjunctive composition, subcritical self-modeling, memoryless chirality,
one to one stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 2.1795 from CL8NK (FP), distance 1.7543 from CL9NK (EP).

Finding: on the FP face no atom is promoted. On the EP face PRIME_POINT,
BRIDGE_COMM, and STITCH_3 are promoted. The common lemmas `sqb_value`,
`sqb_pos`, `sqb_floor_zero`, and `sqb_reference_one` hold independently
of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusStellaratorFusion

namespace Uroboraeus.Physics.SuperconductingQubits

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of superconducting qubits, normalised to one. -/
def qubitScale : ℚ := 1

theorem sqb_value : qubitScale = 1 := rfl

theorem sqb_pos : 0 < qubitScale := by norm_num [qubitScale]

theorem sqb_floor_zero : (0 : ℚ) < qubitScale := sqb_pos

theorem sqb_reference_one : referenceMassSq 1 = (qubitScale : ℝ) := by
  simp [referenceMassSq, qubitScale]

/-- PRIME_POINT expressed for superconducting qubits: the reference
masses form a genuine triple of distinct generation values whose
Vandermonde determinant does not vanish. -/
theorem sqb_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM expressed for superconducting qubits: the canonical
position and momentum operators of the bridge do not commute. -/
theorem sqb_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- STITCH_3 expressed for superconducting qubits: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem sqb_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for superconducting qubits: the scale is
one and positive, the floor bound holds, the EP promoted atoms
PRIME_POINT, BRIDGE_COMM, and STITCH_3 hold, and the reference mass is
realised at generation one. Seven conjuncts. -/
theorem superconducting_qubits_summary :
    qubitScale = 1 ∧ 0 < qubitScale ∧ (0 : ℚ) < qubitScale ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (qubitScale : ℝ) :=
  ⟨sqb_value, sqb_pos, sqb_floor_zero, sqb_prime_point, sqb_bridge_comm,
    sqb_stitch_3, sqb_reference_one⟩

#print axioms superconducting_qubits_summary

end Uroboraeus.Physics.SuperconductingQubits

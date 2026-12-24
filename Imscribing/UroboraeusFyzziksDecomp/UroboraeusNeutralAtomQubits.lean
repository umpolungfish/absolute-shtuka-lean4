/-
# Neutral Atom Qubits

Native Lean incarnation of the CLINK decomposition of catalog entry
`neutral_atom_qubits`, obtained with
`clink_decompose(entry="neutral_atom_qubits", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑛𐑡𐑩𐑗𐑐𐑤𐑚𐑝𐑢𐑓𐑕𐑷⟩
wedge dimensionality, network topology, supervenience coupling,
asymmetric parity, quantum fidelity, moderate kinetics, local scope,
conjunctive composition, subcritical self-modeling, memoryless chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 2.0105 from CL8NK (FP), distance 1.5007 from CL9NK (EP).

Finding: on the FP face no atom is promoted. On the EP face PRIME_POINT,
BRIDGE_COMM, and STITCH_3 are promoted. The common lemmas `naq_value`,
`naq_pos`, `naq_floor_zero`, and `naq_reference_one` hold independently
of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQuantumAnnealing

namespace Uroboraeus.Physics.NeutralAtomQubits

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of neutral atom qubits, normalised to one. -/
def neutralAtomScale : ℚ := 1

theorem naq_value : neutralAtomScale = 1 := rfl

theorem naq_pos : 0 < neutralAtomScale := by norm_num [neutralAtomScale]

theorem naq_floor_zero : (0 : ℚ) < neutralAtomScale := naq_pos

theorem naq_reference_one : referenceMassSq 1 = (neutralAtomScale : ℝ) := by
  simp [referenceMassSq, neutralAtomScale]

/-- PRIME_POINT expressed for neutral atom qubits: the reference masses
form a genuine triple of distinct generation values whose Vandermonde
determinant does not vanish. -/
theorem naq_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM expressed for neutral atom qubits: the canonical
position and momentum operators of the bridge do not commute. -/
theorem naq_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- STITCH_3 expressed for neutral atom qubits: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem naq_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for neutral atom qubits: the scale is one
and positive, the floor bound holds, the EP promoted atoms PRIME_POINT,
BRIDGE_COMM, and STITCH_3 hold, and the reference mass is realised at
generation one. Seven conjuncts. -/
theorem neutral_atom_qubits_summary :
    neutralAtomScale = 1 ∧ 0 < neutralAtomScale ∧
    (0 : ℚ) < neutralAtomScale ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (neutralAtomScale : ℝ) :=
  ⟨naq_value, naq_pos, naq_floor_zero, naq_prime_point, naq_bridge_comm,
    naq_stitch_3, naq_reference_one⟩

#print axioms neutral_atom_qubits_summary

end Uroboraeus.Physics.NeutralAtomQubits

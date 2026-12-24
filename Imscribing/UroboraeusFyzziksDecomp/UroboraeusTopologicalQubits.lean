/-
# Topological Qubits

Native Lean incarnation of the CLINK decomposition of catalog entry
`topological_qubits`, obtained with
`clink_decompose(entry="topological_qubits", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑨𐑸𐑩𐑗𐑐𐑤𐑲𐑵⊙𐑖𐑳𐑷⟩
triangle dimensionality, imscriptive closure topology, supervenience
coupling, asymmetric parity, quantum fidelity, moderate kinetics,
maximal scope, broadcast composition, critical self-modeling, two-step
chirality, many heterogeneous stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₁ on both faces,
distance 0.8351 from CL8NK (FP), distance 1.4786 from CL9NK (EP).

Finding: on the FP face HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, and
TEMPD2 are promoted. On the EP face HOLOBOUND, BRIDGE_COMM,
BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2, and MOAT_BRIDGE_TYPE are
promoted. The common lemmas `tq_value`, `tq_pos`, `tq_floor_zero`, and
`tq_reference_one` hold independently of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusSuperconductingQubits

namespace Uroboraeus.Physics.TopologicalQubits

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic mass scale of topological qubits, normalised to one. -/
def topQubitScale : ℚ := 1

theorem tq_value : topQubitScale = 1 := rfl

theorem tq_pos : 0 < topQubitScale := by norm_num [topQubitScale]

theorem tq_floor_zero : (0 : ℚ) < topQubitScale := tq_pos

theorem tq_reference_one : referenceMassSq 1 = (topQubitScale : ℝ) := by
  simp [referenceMassSq, topQubitScale]

/-- HOLOBOUND expressed for topological qubits: every generation value
lies at or above the characteristic scale (except generation zero,
which the bound exempts), and the scale is attained at generation one. -/
theorem tq_holobound :
    (∀ k : Fin 3, (topQubitScale : ℝ) ≤ referenceMassSq k ∨ k = 0) ∧
    ∃ k : Fin 3, referenceMassSq k = (topQubitScale : ℝ) :=
  ⟨fun k => by fin_cases k <;> simp [referenceMassSq, topQubitScale],
    ⟨1, by simp [referenceMassSq, topQubitScale]⟩⟩

/-- BROADCAST_TRANSCENDENCE expressed for topological qubits: some
generation attains the characteristic scale at a nonnegative mass. -/
theorem tq_broadcast_transcendence :
    ∃ k : Fin 3, referenceMassSq k = (topQubitScale : ℝ) ∧
      0 ≤ referenceMassSq k := by
  refine ⟨1, ?_, by simp [referenceMassSq]⟩
  simp [referenceMassSq, topQubitScale]

/-- PHI_C expressed for topological qubits: the critical square root of
the squared characteristic scale recovers the scale. -/
theorem tq_phi_c :
    Real.sqrt ((topQubitScale : ℝ) ^ 2) = (topQubitScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [topQubitScale]

/-- TEMPD2 expressed for topological qubits: the squared Schwinger term
does not vanish. -/
theorem tq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- BRIDGE_COMM expressed for topological qubits: the canonical position
and momentum operators of the bridge do not commute. -/
theorem tq_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- MOAT_BRIDGE_TYPE expressed for topological qubits: a witness sits
strictly between the dispersive interval and the lattice interval. -/
theorem tq_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧
      (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Uroboræus reconstruction for topological qubits: the scale is one
and positive, the FP promoted atoms HOLOBOUND, BROADCAST_TRANSCENDENCE,
PHI_C, and TEMPD2 hold, the floor bound holds, the EP promoted atoms
BRIDGE_COMM and MOAT_BRIDGE_TYPE hold, and the reference mass is
realised at generation one. Ten conjuncts. -/
theorem topological_qubits_summary :
    topQubitScale = 1 ∧ 0 < topQubitScale ∧
    ((∀ k : Fin 3, (topQubitScale : ℝ) ≤ referenceMassSq k ∨ k = 0) ∧
      ∃ k : Fin 3, referenceMassSq k = (topQubitScale : ℝ)) ∧
    (∃ k : Fin 3, referenceMassSq k = (topQubitScale : ℝ) ∧
      0 ≤ referenceMassSq k) ∧
    Real.sqrt ((topQubitScale : ℝ) ^ 2) = (topQubitScale : ℝ) ∧
    schwingerTerm ^ 2 ≠ 0 ∧ (0 : ℚ) < topQubitScale ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧
      (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = (topQubitScale : ℝ) :=
  ⟨tq_value, tq_pos, tq_holobound, tq_broadcast_transcendence, tq_phi_c,
    tq_tempd2, tq_floor_zero, tq_bridge_comm, tq_moat_bridge_type,
    tq_reference_one⟩

#print axioms topological_qubits_summary

end Uroboraeus.Physics.TopologicalQubits

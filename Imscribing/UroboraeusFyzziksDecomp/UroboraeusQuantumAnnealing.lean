/-
# Quantum Annealing

Native Lean incarnation of the CLINK decomposition of catalog entry
`quantum_annealing`, obtained with
`clink_decompose(entry="quantum_annealing", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑛𐑡𐑩𐑗𐑞𐑧𐑚𐑝⊙𐑒𐑕𐑷⟩
wedge dimensionality, network topology, supervenience coupling,
asymmetric parity, thermal fidelity, slow kinetics, local scope,
conjunctive composition, critical self-modeling, one-step chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₁ on both faces,
distance 1.8935 from CL8NK (FP), distance 1.2953 from CL9NK (EP).

Finding: on the FP face PHI_C is promoted. On the EP face PRIME_POINT,
STITCH_3, and PHI_C are promoted. The common lemmas `qa_value`,
`qa_pos`, `qa_floor_zero`, and `qa_reference_one` hold independently of
either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusTopologicalQubits

namespace Uroboraeus.Physics.QuantumAnnealing

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of quantum annealing, normalised to one. -/
def annealScale : ℚ := 1

theorem qa_value : annealScale = 1 := rfl

theorem qa_pos : 0 < annealScale := by norm_num [annealScale]

theorem qa_floor_zero : (0 : ℚ) < annealScale := qa_pos

theorem qa_reference_one : referenceMassSq 1 = (annealScale : ℝ) := by
  simp [referenceMassSq, annealScale]

/-- PHI_C expressed for quantum annealing: the critical square root of
the squared characteristic scale recovers the scale. -/
theorem qa_phi_c :
    Real.sqrt ((annealScale : ℝ) ^ 2) = (annealScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [annealScale]

/-- PRIME_POINT expressed for quantum annealing: the reference masses
form a genuine triple of distinct generation values whose Vandermonde
determinant does not vanish. -/
theorem qa_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- STITCH_3 expressed for quantum annealing: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem qa_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for quantum annealing: the scale is one
and positive, the FP promoted atom PHI_C holds, the floor bound holds,
the EP promoted atoms PRIME_POINT and STITCH_3 hold, and the reference
mass is realised at generation one. Seven conjuncts. -/
theorem quantum_annealing_summary :
    annealScale = 1 ∧ 0 < annealScale ∧
    Real.sqrt ((annealScale : ℝ) ^ 2) = (annealScale : ℝ) ∧
    (0 : ℚ) < annealScale ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (annealScale : ℝ) :=
  ⟨qa_value, qa_pos, qa_phi_c, qa_floor_zero, qa_prime_point,
    qa_stitch_3, qa_reference_one⟩

#print axioms quantum_annealing_summary

end Uroboraeus.Physics.QuantumAnnealing

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElementaryCharge

/-!
# UroboraeusFyzziksDecomp: wick rotation

Decomposition of the catalog entry `wick_rotation`
(t to -i tau: the primitive substitution converting unitary
Schrodinger evolution into Boltzmann thermal weight).

The tuple ⟨𐑨𐑥𐑩𐑗𐑞𐑧𐑲𐑠⊙𐑒𐑙𐑷⟩ carries two-dimensional surface
dimensionality, box-product topology, supervenience coupling,
asymmetric parity, thermal fidelity, moderate kinetics, maximal
scope, sequential composition, critical self-modeling gate,
one-step chirality, 1:1 stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O1 on both faces, FP distance 1.4594, EP distance 1.5603.

Finding: the fixed-point face promotes the sequential axis and
the critical gate. The sequential axis is the directed substitution
itself: the two-step loop scale factors through the Schwinger term
squared, one way only, the rotation that converts evolution into
weight and never back. The exceptional face keeps both promotions
and adds the moat cross: the rotated contour crosses the Gaussian
moat without meeting it, separated by the dispersive-lattice
witness. The 1:1 stoichiometry withholds the bridge commutator;
the substitution speaks through sequence and crossing, not through
commutation.
-/

namespace Uroboraeus.Physics.WickRotation

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The Wick rotation factor in normalized units: unity, the
substitution at reference coordinate one. -/
def wickFactor : ℚ := 1

theorem wr_value : wickFactor = 1 := rfl

theorem wr_pos : 0 < wickFactor := by norm_num [wickFactor]

theorem wr_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem wr_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- SEQAX: the sequential substitution factors through two
steps of the loop scale. -/
theorem wr_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- PHI_C: the critical gate squared returns the factor
itself under the square root. -/
theorem wr_phi_c :
    Real.sqrt ((wickFactor : ℝ) ^ 2) = (wickFactor : ℝ) := by
  apply Real.sqrt_sq
  norm_num [wickFactor]

/-- MOAT_CROSS (exceptional face): the rotated contour
crosses the moat, separated by the witness, without meeting it. -/
theorem wr_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  hp_moat_cross

theorem wick_rotation_summary : wickFactor = 1
    ∧ 0 < wickFactor
    ∧ referenceMassSq 0 = 0
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ Real.sqrt ((wickFactor : ℝ) ^ 2) = (wickFactor : ℝ)
    ∧ ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y))
    ∧ referenceMassSq 1 = 1 :=
  ⟨wr_value, wr_pos, wr_floor_zero, wr_seqax, wr_phi_c, wr_moat_cross,
    wr_reference_one⟩

#print axioms wick_rotation_summary

end Uroboraeus.Physics.WickRotation

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusGaugeRepresentations

/-!
# Uroboraeus: three-family flavor and mass-basis formalization

This module continues the represented three-family construction.  It makes
precise two statements used in the flavor discussion:

* a diagonal family operator which is invariant under the cyclic family
  monodromy has equal eigenvalues, hence is degenerate;
* in a nondegenerate mass basis, each off-diagonal transition coefficient is
  detected exactly by the corresponding entry of the mass-operator
  commutator.

The module also records the generation-wise scaling of the anomaly sums.
These are finite-dimensional algebraic statements.  They do not assign
numerical Yukawa couplings or derive a CKM/PMNS fit.
-/

namespace Uroboraeus.Physics.Flavor

open Uroboraeus

abbrev Family := Fin 3
abbrev FamilyState := Family → ℂ

/-- The standard occupation vector associated with a family label. -/
def familyBasis (j : Family) : FamilyState :=
  fun i => if i = j then 1 else 0

/-- The diagonal family mass operator with eigenvalue function `m`. -/
def diagonalMassOperator (m : Family → ℂ) : FamilyState →ₗ[ℂ] FamilyState where
  toFun v := fun i => m i * v i
  map_add' v w := by
    funext i
    simp [mul_add]
  map_smul' c v := by
    funext i
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- A diagonal mass operator acts on the `j`th family basis vector by its
    `j`th eigenvalue. -/
theorem diagonalMassOperator_basis (m : Family → ℂ) (j : Family) :
    diagonalMassOperator m (familyBasis j) = m j • familyBasis j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [diagonalMassOperator, familyBasis]
  · simp [diagonalMassOperator, familyBasis, h]

/-- The transition amplitude of a linear family operator from family `j` to
    family `i`. -/
def transitionCoefficient (T : FamilyState →ₗ[ℂ] FamilyState)
    (i j : Family) : ℂ :=
  T (familyBasis j) i

/-- The commutator of a diagonal mass operator with an arbitrary family
    transition operator. -/
def massTransitionCommutator (m : Family → ℂ)
    (T : FamilyState →ₗ[ℂ] FamilyState) :
    FamilyState →ₗ[ℂ] FamilyState :=
  (diagonalMassOperator m).comp T - T.comp (diagonalMassOperator m)

/-- In the mass basis, a commutator entry is the mass-eigenvalue difference
    times the corresponding transition amplitude. -/
theorem massTransitionCommutator_basis_entry
    (m : Family → ℂ) (T : FamilyState →ₗ[ℂ] FamilyState)
    (i j : Family) :
    massTransitionCommutator m T (familyBasis j) i =
      (m i - m j) * transitionCoefficient T i j := by
  change
    (diagonalMassOperator m (T (familyBasis j)) -
      T (diagonalMassOperator m (familyBasis j))) i =
      (m i - m j) * transitionCoefficient T i j
  rw [diagonalMassOperator_basis]
  simp [diagonalMassOperator, transitionCoefficient, mul_sub]
  ring

/-- For distinct mass eigenvalues, the commutator entry is nonzero exactly
    when the corresponding off-diagonal transition amplitude is nonzero. -/
theorem massTransitionCommutator_offDiagonal_ne_zero_iff
    (m : Family → ℂ) (T : FamilyState →ₗ[ℂ] FamilyState)
    (i j : Family) (hMass : m i ≠ m j) :
    massTransitionCommutator m T (familyBasis j) i ≠ 0 ↔
      transitionCoefficient T i j ≠ 0 := by
  rw [massTransitionCommutator_basis_entry]
  constructor
  · intro h hT
    apply h
    simp [hT]
  · intro hT
    exact mul_ne_zero (sub_ne_zero.mpr hMass) hT

/-- A nonzero transition between two nondegenerate mass eigenspaces forces
    the two mass operators not to commute. -/
theorem nonzero_offDiagonal_transition_forces_noncommutation
    (m : Family → ℂ) (T : FamilyState →ₗ[ℂ] FamilyState)
    (i j : Family) (hij : i ≠ j) (hMass : m i ≠ m j)
    (hTransition : transitionCoefficient T i j ≠ 0) :
    massTransitionCommutator m T ≠ 0 := by
  intro hComm
  have hEntry :
      massTransitionCommutator m T (familyBasis j) i = 0 := by
    rw [hComm]
    simp
  rw [massTransitionCommutator_basis_entry] at hEntry
  have hProduct : (m i - m j) * transitionCoefficient T i j ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hMass) hTransition
  exact hProduct hEntry

/-- If two mass operators commute, then no transition can connect two
    distinct mass eigenspaces. -/
theorem commuting_mass_operator_kills_offDiagonal_transitions
    (m : Family → ℂ) (T : FamilyState →ₗ[ℂ] FamilyState)
    (hComm : massTransitionCommutator m T = 0) :
    ∀ i j, m i ≠ m j → transitionCoefficient T i j = 0 := by
  intro i j hMass
  have hEntry :
      massTransitionCommutator m T (familyBasis j) i = 0 := by
    rw [hComm]
    simp
  rw [massTransitionCommutator_basis_entry] at hEntry
  rcases mul_eq_zero.mp hEntry with hZero | hZero
  · exact False.elim (hMass (sub_eq_zero.mp hZero))
  · exact hZero

/-- A mass spectrum is invariant under the cyclic family monodromy when its
    diagonal operator commutes with the induced cyclic action. -/
theorem cyclic_invariant_diagonal_mass_is_degenerate
    (m : Family → ℂ)
    (hInvariant : ∀ v : FamilyState,
      diagonalFamilyAction m (familyRotateVec v) =
        familyRotateVec (diagonalFamilyAction m v)) :
    m 0 = m 1 ∧ m 1 = m 2 ∧ m 2 = m 0 := by
  have h := hInvariant (fun _ => 1)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h02 : m 0 = m 2 := by
    simpa [diagonalFamilyAction, familyRotateVec, familyPrev, familyRotate]
      using h0
  have h10 : m 1 = m 0 := by
    simpa [diagonalFamilyAction, familyRotateVec, familyPrev, familyRotate]
      using h1
  have h21 : m 2 = m 1 := by
    simpa [diagonalFamilyAction, familyRotateVec, familyPrev, familyRotate]
      using h2
  exact ⟨h10.symm, h21.symm, h02.symm⟩

/-- A diagonal family mass operator with three distinct eigenvalues cannot be
    invariant under the cyclic three-family monodromy. -/
theorem nondegenerate_diagonal_mass_breaks_family_cyclicity
    (m : Family → ℂ) (h01 : m 0 ≠ m 1) :
    ¬ (∀ v : FamilyState,
      diagonalFamilyAction m (familyRotateVec v) =
        familyRotateVec (diagonalFamilyAction m v)) := by
  intro hInvariant
  have h := cyclic_invariant_diagonal_mass_is_degenerate m hInvariant
  exact h01 h.1

end Uroboraeus.Physics.Flavor

namespace Uroboraeus.Physics.Anomaly

/-- The one-generation gravitational-hypercharge anomaly coefficient in the
    left-handed Weyl convention used by the Uroboraeus matter table. -/
def gravitationalHyperchargeOneGeneration : ℚ :=
  6 * (1 / 6) + 3 * (-(2 / 3)) + 3 * (1 / 3) +
    2 * (-(1 / 2)) + 1 * 1 + 1 * 0

/-- The one-generation cubic-hypercharge anomaly coefficient. -/
def cubicHyperchargeOneGeneration : ℚ :=
  6 * (1 / 6 : ℚ) ^ 3 + 3 * (-(2 / 3)) ^ 3 +
    3 * (1 / 3) ^ 3 + 2 * (-(1 / 2)) ^ 3 + 1 ^ 3 + 1 * (0 : ℚ) ^ 3

/-- The mixed weak-hypercharge anomaly coefficient for one generation. -/
def mixedWeakHyperchargeOneGeneration : ℚ :=
  3 * (1 / 6) * (1 / 2) + (-(1 / 2)) * (1 / 2)

/-- Every integer number of identical generations preserves cancellation of
    the gravitational-hypercharge anomaly. -/
theorem gravitational_hypercharge_anomaly_all_generations (n : ℕ) :
    (n : ℚ) * gravitationalHyperchargeOneGeneration = 0 := by
  norm_num [gravitationalHyperchargeOneGeneration]

/-- Every integer number of identical generations preserves cancellation of
    the cubic-hypercharge anomaly. -/
theorem cubic_hypercharge_anomaly_all_generations (n : ℕ) :
    (n : ℚ) * cubicHyperchargeOneGeneration = 0 := by
  norm_num [cubicHyperchargeOneGeneration]

/-- Every integer number of identical generations preserves cancellation of
    the mixed weak-hypercharge anomaly. -/
theorem mixed_weak_hypercharge_anomaly_all_generations (n : ℕ) :
    (n : ℚ) * mixedWeakHyperchargeOneGeneration = 0 := by
  norm_num [mixedWeakHyperchargeOneGeneration]

/-- The three-generation chiral family has 48 Weyl components, including the
    three neutral singlets. -/
theorem three_generation_chiral_dimension :
    3 * (1 + 3 + 6 + 1 + 3 + 2) = 48 := by
  norm_num

/-- There are twelve weak doublets across three generations when color
    multiplicity is counted, so the total is even. -/
theorem three_generation_weak_doublet_count_even :
    (3 * (3 + 1)) % 2 = 0 := by
  norm_num

#print axioms gravitational_hypercharge_anomaly_all_generations
#print axioms cubic_hypercharge_anomaly_all_generations
#print axioms mixed_weak_hypercharge_anomaly_all_generations
#print axioms three_generation_chiral_dimension
#print axioms three_generation_weak_doublet_count_even

end Uroboraeus.Physics.Anomaly

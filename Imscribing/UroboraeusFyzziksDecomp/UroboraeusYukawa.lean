import Imscribing.UroboraeusFyzziksDecomp.UroboraeusSpectralInvariants

/-!
# Uroboraeus: three-family Spin(10) Yukawa selection rules

This module formalizes the family-index consequences of the three spinor
bilinear channels stated in the Uroboraeus derivation:

* the `10` and `126` channels have symmetric family couplings;
* the `120` channel has an alternating family coupling.

It constructs the canonical symmetric/alternating decomposition of an
arbitrary `3 × 3` complex family matrix and proves that a channel-weighted
Yukawa matrix has exactly the symmetric contribution from `10 ⊕ 126` and the
alternating contribution from `120`.

The module deliberately does not assign numerical channel coefficients,
Clebsch coefficients, or Higgs vacuum expectation values.  The source states
that these must be derived from the native transition algebra and that the
numerical Yukawa entries remain undetermined.
-/

namespace Uroboraeus.Physics.Yukawa

abbrev Family := Fin 3
abbrev FamilyMatrix := Matrix Family Family ℂ

/-- A family matrix symmetric under interchange of its two family indices. -/
def IsSymmetric (Y : FamilyMatrix) : Prop :=
  ∀ i j, Y i j = Y j i

/-- A family matrix alternating under interchange of its two family indices. -/
def IsAlternating (Y : FamilyMatrix) : Prop :=
  ∀ i j, Y i j = -Y j i

/-- Symmetric projection of an arbitrary family matrix. -/
noncomputable def symmetricPart (Y : FamilyMatrix) : FamilyMatrix :=
  fun i j => (Y i j + Y j i) / 2

/-- Alternating projection of an arbitrary family matrix. -/
noncomputable def alternatingPart (Y : FamilyMatrix) : FamilyMatrix :=
  fun i j => (Y i j - Y j i) / 2

/-- The symmetric projection is symmetric. -/
theorem symmetricPart_isSymmetric (Y : FamilyMatrix) :
    IsSymmetric (symmetricPart Y) := by
  intro i j
  change (Y i j + Y j i) / 2 = (Y j i + Y i j) / 2
  ring

/-- The alternating projection is alternating. -/
theorem alternatingPart_isAlternating (Y : FamilyMatrix) :
    IsAlternating (alternatingPart Y) := by
  intro i j
  change (Y i j - Y j i) / 2 = -((Y j i - Y i j) / 2)
  ring

/-- Every family matrix is the sum of its symmetric and alternating parts. -/
theorem symmetricPart_add_alternatingPart (Y : FamilyMatrix) :
    ∀ i j, symmetricPart Y i j + alternatingPart Y i j = Y i j := by
  intro i j
  change (Y i j + Y j i) / 2 + (Y i j - Y j i) / 2 = Y i j
  ring

/-- The symmetric projection fixes a symmetric family matrix. -/
theorem symmetricPart_eq_self (Y : FamilyMatrix) (hY : IsSymmetric Y) :
    symmetricPart Y = Y := by
  ext i j
  change (Y i j + Y j i) / 2 = Y i j
  rw [hY i j]
  ring

/-- The alternating projection fixes an alternating family matrix. -/
theorem alternatingPart_eq_self (Y : FamilyMatrix)
    (hY : IsAlternating Y) : alternatingPart Y = Y := by
  ext i j
  change (Y i j - Y j i) / 2 = Y i j
  rw [hY i j]
  ring

/-- The alternating projection vanishes precisely on symmetric matrices. -/
theorem isSymmetric_iff_alternatingPart_eq_zero (Y : FamilyMatrix) :
    IsSymmetric Y ↔ alternatingPart Y = 0 := by
  constructor
  · intro hY
    ext i j
    change (Y i j - Y j i) / 2 = 0
    rw [hY i j]
    ring
  · intro hY i j
    have hij : (Y i j - Y j i) / 2 = 0 := by
      have h := congrFun (congrFun hY i) j
      simpa [alternatingPart] using h
    linear_combination (2 * hij)

/-- The symmetric projection vanishes precisely on alternating matrices. -/
theorem isAlternating_iff_symmetricPart_eq_zero (Y : FamilyMatrix) :
    IsAlternating Y ↔ symmetricPart Y = 0 := by
  constructor
  · intro hY
    ext i j
    change (Y i j + Y j i) / 2 = 0
    rw [hY i j]
    ring
  · intro hY i j
    have hij : (Y i j + Y j i) / 2 = 0 := by
      have h := congrFun (congrFun hY i) j
      simpa [symmetricPart] using h
    linear_combination (2 * hij)

/-- Uniqueness of the symmetric/alternating decomposition. -/
theorem symmetric_alternating_decomposition_unique
    (Y S A : FamilyMatrix)
    (hS : IsSymmetric S) (hA : IsAlternating A)
    (hDecomp : ∀ i j, Y i j = S i j + A i j) :
    S = symmetricPart Y ∧ A = alternatingPart Y := by
  constructor
  · ext i j
    have hij := hDecomp i j
    have hji := hDecomp j i
    rw [hS j i, hA j i] at hji
    change S i j = (Y i j + Y j i) / 2
    rw [hij, hji]
    ring
  · ext i j
    have hij := hDecomp i j
    have hji := hDecomp j i
    rw [hS j i, hA j i] at hji
    change A i j = (Y i j - Y j i) / 2
    rw [hij, hji]
    ring

/-- The three Spin(10) spinor-bilinear channels listed in the source. -/
inductive Spin10YukawaChannel where
  | vector10
  | threeForm120
  | fiveForm126
  deriving DecidableEq, Fintype, Repr

/-- The family-index exchange rule associated with each Spin(10) channel. -/
def channelAllows (r : Spin10YukawaChannel) (Y : FamilyMatrix) : Prop :=
  match r with
  | .vector10 => IsSymmetric Y
  | .threeForm120 => IsAlternating Y
  | .fiveForm126 => IsSymmetric Y

theorem vector10_channel_symmetric (Y : FamilyMatrix)
    (h : channelAllows .vector10 Y) : IsSymmetric Y := h

theorem threeForm120_channel_alternating (Y : FamilyMatrix)
    (h : channelAllows .threeForm120 Y) : IsAlternating Y := h

theorem fiveForm126_channel_symmetric (Y : FamilyMatrix)
    (h : channelAllows .fiveForm126 Y) : IsSymmetric Y := h

/-- The family-index coupling matrices for the three Spin(10) channels. -/
structure ThreeFamilyYukawaChannels where
  vector10 : FamilyMatrix
  threeForm120 : FamilyMatrix
  fiveForm126 : FamilyMatrix
  vector10_symmetric : IsSymmetric vector10
  threeForm120_alternating : IsAlternating threeForm120
  fiveForm126_symmetric : IsSymmetric fiveForm126

/-- A generic electroweak/GUT-weighted sum of the three family channels.
    The weights are parameters, not predicted constants. -/
def assembleFamilyYukawa (C : ThreeFamilyYukawaChannels)
    (v10 v120 v126 : ℂ) : FamilyMatrix :=
  fun i j => v10 * C.vector10 i j +
    v120 * C.threeForm120 i j +
    v126 * C.fiveForm126 i j

/-- The symmetric part of the combined coupling comes exactly from the
    symmetric `10` and `126` channels. -/
theorem assembleFamilyYukawa_symmetricPart
    (C : ThreeFamilyYukawaChannels) (v10 v120 v126 : ℂ) :
    ∀ i j, symmetricPart (assembleFamilyYukawa C v10 v120 v126) i j =
      v10 * C.vector10 i j + v126 * C.fiveForm126 i j := by
  intro i j
  have hs10 : C.vector10 j i = C.vector10 i j :=
    C.vector10_symmetric j i
  have ha120 : C.threeForm120 j i = -C.threeForm120 i j :=
    C.threeForm120_alternating j i
  have hs126 : C.fiveForm126 j i = C.fiveForm126 i j :=
    C.fiveForm126_symmetric j i
  change
    ((v10 * C.vector10 i j + v120 * C.threeForm120 i j +
        v126 * C.fiveForm126 i j) +
      (v10 * C.vector10 j i + v120 * C.threeForm120 j i +
        v126 * C.fiveForm126 j i)) / 2 =
      v10 * C.vector10 i j + v126 * C.fiveForm126 i j
  rw [hs10, ha120, hs126]
  ring

/-- The alternating part of the combined coupling comes exactly from the
    antisymmetric `120` channel. -/
theorem assembleFamilyYukawa_alternatingPart
    (C : ThreeFamilyYukawaChannels) (v10 v120 v126 : ℂ) :
    ∀ i j, alternatingPart (assembleFamilyYukawa C v10 v120 v126) i j =
      v120 * C.threeForm120 i j := by
  intro i j
  have hs10 : C.vector10 j i = C.vector10 i j :=
    C.vector10_symmetric j i
  have ha120 : C.threeForm120 j i = -C.threeForm120 i j :=
    C.threeForm120_alternating j i
  have hs126 : C.fiveForm126 j i = C.fiveForm126 i j :=
    C.fiveForm126_symmetric j i
  change
    ((v10 * C.vector10 i j + v120 * C.threeForm120 i j +
        v126 * C.fiveForm126 i j) -
      (v10 * C.vector10 j i + v120 * C.threeForm120 j i +
        v126 * C.fiveForm126 j i)) / 2 =
      v120 * C.threeForm120 i j
  rw [hs10, ha120, hs126]
  ring

/-- If the `120` channel is switched off, the assembled family coupling is
    symmetric. -/
theorem assembleFamilyYukawa_symmetric_of_v120_zero
    (C : ThreeFamilyYukawaChannels) (v10 v120 v126 : ℂ)
    (hv : v120 = 0) :
    IsSymmetric (assembleFamilyYukawa C v10 v120 v126) := by
  intro i j
  change v10 * C.vector10 i j + v120 * C.threeForm120 i j +
      v126 * C.fiveForm126 i j =
    v10 * C.vector10 j i + v120 * C.threeForm120 j i +
      v126 * C.fiveForm126 j i
  rw [hv, C.vector10_symmetric i j, C.fiveForm126_symmetric i j]
  ring

/-- If both symmetric channels are switched off, the assembled coupling is
    alternating. -/
theorem assembleFamilyYukawa_alternating_of_symmetric_vevs_zero
    (C : ThreeFamilyYukawaChannels) (v10 v120 v126 : ℂ)
    (h10 : v10 = 0) (h126 : v126 = 0) :
    IsAlternating (assembleFamilyYukawa C v10 v120 v126) := by
  intro i j
  change v10 * C.vector10 i j + v120 * C.threeForm120 i j +
      v126 * C.fiveForm126 i j =
    -(v10 * C.vector10 j i + v120 * C.threeForm120 j i +
      v126 * C.fiveForm126 j i)
  rw [h10, h126, C.threeForm120_alternating i j]
  ring

/-- If the `120` family tensor is nonzero, the combined coupling is
    symmetric exactly when its `120` weight vanishes.  This makes explicit
    that a nonzero alternating channel cannot be hidden inside the symmetric
    `10 ⊕ 126` contribution. -/
theorem assembleFamilyYukawa_symmetric_iff_v120_zero
    (C : ThreeFamilyYukawaChannels) (v10 v120 v126 : ℂ)
    (h120 : ∃ i j, C.threeForm120 i j ≠ 0) :
    IsSymmetric (assembleFamilyYukawa C v10 v120 v126) ↔ v120 = 0 := by
  rw [isSymmetric_iff_alternatingPart_eq_zero]
  constructor
  · intro hZero
    obtain ⟨i, j, hEntry⟩ := h120
    have h := congrFun (congrFun hZero i) j
    rw [assembleFamilyYukawa_alternatingPart] at h
    rcases mul_eq_zero.mp h with hWeight | hCoefficient
    · exact hWeight
    · exact False.elim (hEntry hCoefficient)
  · intro hWeight
    exact (isSymmetric_iff_alternatingPart_eq_zero
      (assembleFamilyYukawa C v10 v120 v126)).mp
      (assembleFamilyYukawa_symmetric_of_v120_zero C v10 v120 v126 hWeight)

/-- The `10 ⊕ 126` family-symmetric sector has six independent upper-triangle
    positions for three families. -/
theorem symmetric_family_upper_triangle_count :
    (Finset.univ.filter
      (fun p : Family × Family => p.1 ≤ p.2)).card = 6 := by
  decide

/-- The `120` family-alternating sector has three independent strict
    upper-triangle positions for three families. -/
theorem alternating_family_strict_upper_triangle_count :
    (Finset.univ.filter
      (fun p : Family × Family => p.1 < p.2)).card = 3 := by
  decide

/-- A symmetric `3 × 3` family matrix is determined by its upper triangle. -/
theorem symmetric_matrix_ext_of_upper_triangle
    (A B : FamilyMatrix) (hA : IsSymmetric A) (hB : IsSymmetric B)
    (hUpper : ∀ i j, i ≤ j → A i j = B i j) : A = B := by
  ext i j
  by_cases hij : i ≤ j
  · exact hUpper i j hij
  · have hji : j ≤ i := le_of_not_ge hij
    calc
      A i j = A j i := hA i j
      _ = B j i := hUpper j i hji
      _ = B i j := (hB i j).symm

/-- A diagonal entry of an alternating complex matrix is zero. -/
theorem alternating_matrix_diagonal_zero
    (A : FamilyMatrix) (hA : IsAlternating A) (i : Family) : A i i = 0 := by
  have h := hA i i
  linear_combination ((1 / 2 : ℂ) * h)

/-- An alternating `3 × 3` family matrix is determined by its strict upper
    triangle. -/
theorem alternating_matrix_ext_of_strict_upper_triangle
    (A B : FamilyMatrix) (hA : IsAlternating A) (hB : IsAlternating B)
    (hUpper : ∀ i j, i < j → A i j = B i j) : A = B := by
  ext i j
  by_cases hij : i < j
  · exact hUpper i j hij
  · by_cases hji : j < i
    · calc
        A i j = -A j i := hA i j
        _ = -B j i := congrArg Neg.neg (hUpper j i hji)
        _ = B i j := by
          rw [hB i j]
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [alternating_matrix_diagonal_zero A hA i,
        alternating_matrix_diagonal_zero B hB i]

/-- The symmetric square of a sixteen-dimensional spinor has dimension 136,
    exactly `10 + 126`. -/
theorem spinor_symmetric_square_dimension : 16 * 17 / 2 = 10 + 126 := by
  norm_num

/-- The alternating square of a sixteen-dimensional spinor has dimension 120,
    matching the `120` channel. -/
theorem spinor_alternating_square_dimension : 16 * 15 / 2 = 120 := by
  norm_num

/-- The symmetric and alternating spinor-square dimensions sum to 256. -/
theorem spinor_tensor_square_dimension_accounting :
    16 * 16 = (16 * 17 / 2) + (16 * 15 / 2) := by
  norm_num

/-- Dimension accounting for the three channels in `16 ⊗ 16`.  This is a
    consistency check on the decomposition stated in the manuscript; it is
    not by itself a proof of the Spin(10)-equivariant decomposition. -/
theorem spin10_yukawa_channel_dimension_accounting :
    16 * 16 = 10 + 120 + 126 := by
  norm_num

#print axioms symmetricPart_isSymmetric
#print axioms alternatingPart_isAlternating
#print axioms symmetricPart_add_alternatingPart
#print axioms symmetricPart_eq_self
#print axioms alternatingPart_eq_self
#print axioms isSymmetric_iff_alternatingPart_eq_zero
#print axioms isAlternating_iff_symmetricPart_eq_zero
#print axioms symmetric_alternating_decomposition_unique
#print axioms vector10_channel_symmetric
#print axioms threeForm120_channel_alternating
#print axioms fiveForm126_channel_symmetric
#print axioms assembleFamilyYukawa_symmetricPart
#print axioms assembleFamilyYukawa_alternatingPart
#print axioms assembleFamilyYukawa_symmetric_of_v120_zero
#print axioms assembleFamilyYukawa_alternating_of_symmetric_vevs_zero
#print axioms assembleFamilyYukawa_symmetric_iff_v120_zero
#print axioms symmetric_family_upper_triangle_count
#print axioms alternating_family_strict_upper_triangle_count
#print axioms symmetric_matrix_ext_of_upper_triangle
#print axioms alternating_matrix_diagonal_zero
#print axioms alternating_matrix_ext_of_strict_upper_triangle
#print axioms spinor_symmetric_square_dimension
#print axioms spinor_alternating_square_dimension
#print axioms spinor_tensor_square_dimension_accounting
#print axioms spin10_yukawa_channel_dimension_accounting

end Uroboraeus.Physics.Yukawa

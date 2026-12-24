import Mathlib

/-!
# Uroboraeus: mass-basis commutants and Spin(10) Yukawa channels

This file formalizes the exact commutant of a diagonal family mass operator.
It then combines that result with the symmetric `10`/`126` and alternating
`120` family-channel decomposition.

The main consequence is deliberately conditional and exact: in a family basis
with pairwise distinct mass eigenvalues, a Yukawa operator commuting with the
mass operator is diagonal.  If that Yukawa operator is written as a sum of a
symmetric contribution and an alternating contribution, the alternating
contribution must vanish.  Thus a nonzero `120` contribution necessarily
produces a nonzero mass-basis commutator in this setting.
-/

namespace Uroboraeus
namespace Physics
namespace MassCommutant

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]

/-- The family mass operator in its diagonal mass basis. -/
def massDiagonal (m : ι → K) : Matrix ι ι K := Matrix.diagonal m

/-- A matrix has no transitions between distinct mass eigenspaces. -/
def PreservesMassBlocks (m : ι → K) (A : Matrix ι ι K) : Prop :=
  ∀ i j, m i ≠ m j → A i j = 0

/-- A matrix is diagonal in the selected family basis. -/
def IsDiagonal (A : Matrix ι ι K) : Prop :=
  ∀ i j, i ≠ j → A i j = 0

/-- Left multiplication by the diagonal mass operator multiplies row `i`
by its mass eigenvalue. -/
lemma massDiagonal_left_mul_apply
    (m : ι → K) (A : Matrix ι ι K) (i j : ι) :
    (massDiagonal m * A) i j = m i * A i j := by
  simp only [Matrix.mul_apply, massDiagonal, Matrix.diagonal]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    simp [hki.symm]
  · simp

/-- Right multiplication by the diagonal mass operator multiplies column `j`
by its mass eigenvalue. -/
lemma massDiagonal_right_mul_apply
    (m : ι → K) (A : Matrix ι ι K) (i j : ι) :
    (A * massDiagonal m) i j = A i j * m j := by
  simp only [Matrix.mul_apply, massDiagonal, Matrix.diagonal]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    simp [hkj]
  · simp

/-- Entrywise form of the mass-basis commutator. -/
theorem massCommutator_apply
    (m : ι → K) (A : Matrix ι ι K) (i j : ι) :
    (massDiagonal m * A - A * massDiagonal m) i j =
      (m i - m j) * A i j := by
  simp only [Matrix.sub_apply, massDiagonal_left_mul_apply,
    massDiagonal_right_mul_apply]
  ring

/-- Exact commutant theorem, including degenerate mass eigenspaces:
`A` commutes with the diagonal mass operator iff `A` has no matrix entries
connecting unequal mass eigenvalues. -/
theorem commute_iff_preservesMassBlocks
    (m : ι → K) (A : Matrix ι ι K) :
    massDiagonal m * A = A * massDiagonal m ↔ PreservesMassBlocks m A := by
  constructor
  · intro h i j hij
    have hzero : (massDiagonal m * A - A * massDiagonal m) i j = 0 := by
      rw [h]
      simp
    rw [massCommutator_apply] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hij)
  · intro h
    ext i j
    have hscalar :
        (massDiagonal m * A) i j - (A * massDiagonal m) i j = 0 := by
      rw [massDiagonal_left_mul_apply, massDiagonal_right_mul_apply]
      by_cases hmij : m i = m j
      · rw [hmij]
        ring
      · simp [h i j hmij]
    exact sub_eq_zero.mp hscalar

/-- For pairwise distinct masses, the full commutant consists exactly of
matrices diagonal in the mass basis. -/
theorem commute_iff_diagonal
    (m : ι → K) (A : Matrix ι ι K)
    (hm : Function.Injective m) :
    massDiagonal m * A = A * massDiagonal m ↔ IsDiagonal A := by
  rw [commute_iff_preservesMassBlocks]
  constructor
  · intro h i j hij
    apply h i j
    intro heq
    exact hij (hm heq)
  · intro h i j hij
    have hij' : i ≠ j := by
      intro heq
      apply hij
      simpa [heq]
    exact h i j hij'

/-- A nonzero transition between two distinct mass eigenspaces forces a
nonzero commutator with the diagonal mass operator. -/
theorem nonzero_transition_forces_noncommutation
    (m : ι → K) (A : Matrix ι ι K)
    (hm : Function.Injective m)
    {i j : ι} (hij : i ≠ j) (hA : A i j ≠ 0) :
    massDiagonal m * A ≠ A * massDiagonal m := by
  intro hcomm
  have hdiag : IsDiagonal A :=
    (commute_iff_diagonal m A hm).mp hcomm
  exact hA (hdiag i j hij)

/-- Coordinate characterization of a symmetric family channel. -/
def IsSymmetric (S : Matrix ι ι K) : Prop :=
  ∀ i j, S j i = S i j

/-- Coordinate characterization of an alternating family channel.
The diagonal-zero clause is included explicitly, as in the alternating
Spin(10) `120` family tensor. -/
def IsAlternating (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A j i = -A i j

/-- Commuting a diagonal mass operator with a symmetric channel produces an
alternating matrix.  Thus the mass commutator exchanges the symmetric and
alternating family-channel parities. -/
theorem massCommutator_of_symmetric_isAlternating
    (m : ι → K) (S : Matrix ι ι K)
    (hS : IsSymmetric S) :
    IsAlternating (massDiagonal m * S - S * massDiagonal m) := by
  constructor
  · intro i
    rw [massCommutator_apply]
    ring
  · intro i j
    simp only [massCommutator_apply]
    rw [hS i j]
    ring

/-- Commuting a diagonal mass operator with an alternating channel produces a
symmetric matrix.  This is the complementary parity exchange to
`massCommutator_of_symmetric_isAlternating`. -/
theorem massCommutator_of_alternating_isSymmetric
    (m : ι → K) (A : Matrix ι ι K)
    (hA : IsAlternating A) :
    IsSymmetric (massDiagonal m * A - A * massDiagonal m) := by
  intro i j
  simp only [massCommutator_apply]
  rw [hA.2 i j]
  ring

/-- The mass commutator is additive in the family transition matrix. -/
theorem massCommutator_add
    (m : ι → K) (S A : Matrix ι ι K) :
    massDiagonal m * (S + A) - (S + A) * massDiagonal m =
      (massDiagonal m * S - S * massDiagonal m) +
        (massDiagonal m * A - A * massDiagonal m) := by
  ext i j
  simp only [Matrix.add_apply, massCommutator_apply]
  ring

/-- Over a field in which `2` is nonzero, the symmetric and alternating
matrix subspaces intersect only in zero. -/
theorem symmetric_alternating_eq_zero
    (B : Matrix ι ι K)
    (hS : IsSymmetric B) (hA : IsAlternating B)
    (hTwo : (2 : K) ≠ 0) :
    B = 0 := by
  ext i j
  by_cases hij : i = j
  · subst j
    exact hA.1 i
  · have htwice : (2 : K) * B i j = 0 := by
      calc
        (2 : K) * B i j = B i j + B i j := by ring
        _ = B i j + B j i := by rw [hS i j]
        _ = B i j + -B i j := by rw [hA.2 i j]
        _ = 0 := by ring
    exact (mul_eq_zero.mp htwice).resolve_left hTwo

/-- A symmetric and an alternating family channel cannot cancel in the mass
commutator.  If their sum commutes with the diagonal mass operator, then each
channel separately commutes with it.  This statement also holds for degenerate
mass spectra. -/
theorem commute_sum_iff_commute_each_channel
    (m : ι → K) (S A : Matrix ι ι K)
    (hS : IsSymmetric S) (hA : IsAlternating A)
    (hTwo : (2 : K) ≠ 0) :
    massDiagonal m * (S + A) = (S + A) * massDiagonal m ↔
      (massDiagonal m * S = S * massDiagonal m) ∧
        (massDiagonal m * A = A * massDiagonal m) := by
  constructor
  · intro hcomm
    have htotal :
        massDiagonal m * (S + A) - (S + A) * massDiagonal m = 0 := by
      rw [hcomm]
      simp
    have hsumzero :
        (massDiagonal m * S - S * massDiagonal m) +
          (massDiagonal m * A - A * massDiagonal m) = 0 := by
      rw [← massCommutator_add m S A]
      exact htotal
    have hCSalt :
        IsAlternating (massDiagonal m * S - S * massDiagonal m) :=
      massCommutator_of_symmetric_isAlternating m S hS
    have hCAsym :
        IsSymmetric (massDiagonal m * A - A * massDiagonal m) :=
      massCommutator_of_alternating_isSymmetric m A hA
    have hCAeq :
        massDiagonal m * A - A * massDiagonal m =
          -(massDiagonal m * S - S * massDiagonal m) := by
      ext i j
      simp only [Matrix.neg_apply]
      have hentry :
          (massDiagonal m * S - S * massDiagonal m) i j +
            (massDiagonal m * A - A * massDiagonal m) i j = 0 := by
        have h := congrFun (congrFun hsumzero i) j
        simpa only [Matrix.add_apply] using h
      linear_combination hentry
    have hCAalt :
        IsAlternating (massDiagonal m * A - A * massDiagonal m) := by
      constructor
      · intro i
        rw [massCommutator_apply]
        ring
      · intro i j
        have h1 := congrFun (congrFun hCAeq j) i
        have h3 := congrFun (congrFun hCAeq i) j
        simp only [Matrix.neg_apply] at h1 h3
        rw [h1, hCSalt.2 i j, ← h3]
    have hCAzero : massDiagonal m * A - A * massDiagonal m = 0 :=
      symmetric_alternating_eq_zero _ hCAsym hCAalt hTwo
    have hCSzero : massDiagonal m * S - S * massDiagonal m = 0 := by
      rw [hCAzero] at hsumzero
      simpa using hsumzero
    exact ⟨sub_eq_zero.mp hCSzero, sub_eq_zero.mp hCAzero⟩
  · rintro ⟨hScomm, hAcomm⟩
    calc
      massDiagonal m * (S + A) =
          massDiagonal m * S + massDiagonal m * A := by
            simp [mul_add]
      _ = S * massDiagonal m + A * massDiagonal m := by
            rw [hScomm, hAcomm]
      _ = (S + A) * massDiagonal m := by
            simp [add_mul]

/-- In a nondegenerate mass basis, a commuting sum of a symmetric channel and
an alternating channel has zero alternating part and a diagonal symmetric
part.  The hypotheses match the `10 ⊕ 126` symmetric channels and the `120`
alternating channel. -/
theorem symmetric_alternating_commutant_iff
    (m : ι → K) (S A : Matrix ι ι K)
    (hm : Function.Injective m)
    (hS : IsSymmetric S)
    (hA : IsAlternating A)
    (hTwo : (2 : K) ≠ 0) :
    massDiagonal m * (S + A) = (S + A) * massDiagonal m ↔
      A = 0 ∧ IsDiagonal S := by
  constructor
  · intro hcomm
    have hchannels :=
      (commute_sum_iff_commute_each_channel m S A hS hA hTwo).mp hcomm
    have hSdiag : IsDiagonal S :=
      (commute_iff_diagonal m S hm).mp hchannels.1
    have hAdiag : IsDiagonal A :=
      (commute_iff_diagonal m A hm).mp hchannels.2
    have hAzero : A = 0 := by
      ext i j
      by_cases hij : i = j
      · subst j
        exact hA.1 i
      · exact hAdiag i j hij
    exact ⟨hAzero, hSdiag⟩
  · rintro ⟨hAzero, hSdiag⟩
    apply (commute_iff_diagonal m (S + A) hm).2
    intro i j hij
    have hSij : S i j = 0 := hSdiag i j hij
    simp [hAzero, hSij]

/-- The preceding statement specializes to complex Yukawa matrices without
any extra characteristic hypothesis. -/
theorem complex_symmetric_alternating_commutant_iff
    (m : ι → ℂ) (S A : Matrix ι ι ℂ)
    (hm : Function.Injective m)
    (hS : IsSymmetric S)
    (hA : IsAlternating A) :
    massDiagonal m * (S + A) = (S + A) * massDiagonal m ↔
      A = 0 ∧ IsDiagonal S := by
  apply symmetric_alternating_commutant_iff m S A hm hS hA
  norm_num

/-- Consequently, if the aggregate `120` contribution is nonzero, a
nondegenerate family mass operator cannot commute with the assembled
symmetric-plus-alternating Yukawa operator. -/
theorem nonzero_alternating_channel_forces_yukawa_mass_mixing
    (m : ι → ℂ) (S A : Matrix ι ι ℂ)
    (hm : Function.Injective m)
    (hS : IsSymmetric S)
    (hA : IsAlternating A)
    (hAne : A ≠ 0) :
    massDiagonal m * (S + A) ≠ (S + A) * massDiagonal m := by
  intro hcomm
  have hzero :=
    (complex_symmetric_alternating_commutant_iff m S A hm hS hA).mp hcomm
  exact hAne hzero.1

#print axioms massCommutator_apply
#print axioms commute_iff_preservesMassBlocks
#print axioms commute_iff_diagonal
#print axioms nonzero_transition_forces_noncommutation
#print axioms massCommutator_of_symmetric_isAlternating
#print axioms massCommutator_of_alternating_isSymmetric
#print axioms massCommutator_add
#print axioms symmetric_alternating_eq_zero
#print axioms commute_sum_iff_commute_each_channel
#print axioms symmetric_alternating_commutant_iff
#print axioms complex_symmetric_alternating_commutant_iff
#print axioms nonzero_alternating_channel_forces_yukawa_mass_mixing

end MassCommutant
end Physics
end Uroboraeus

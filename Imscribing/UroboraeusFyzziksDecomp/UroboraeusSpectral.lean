import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMassMixing

/-!
# Uroboraeus: spectral diagonalization and positivity of family mass operators

This module makes the spectral meaning of `V diag(d) Vᴴ` explicit.

* `ColumnOrthonormal V` is the right-unitarity identity needed for the
  columns of `V` to be eigenvectors of `V diag(d) Vᴴ`.
* Under that identity, every column is an eigenvector with its prescribed
  eigenvalue, and the columns are linearly independent.
* Independently of unitarity, `V diag(d) Vᴴ` is positive semidefinite whenever
  all real weights `d k` are nonnegative.  The proof is the exact quadratic
  factorization into a sum of weighted squared moduli.

The positivity result deliberately does not assume `V` is unitary: it is a
property of every matrix of the form `V D Vᴴ` with `D ≥ 0`.
-/

namespace Uroboraeus.Physics.Spectral

open Uroboraeus.Physics.Flavor
open Uroboraeus.Physics.MassMixing
open Uroboraeus.Physics.CKM

abbrev Family := Fin 3

/-- Explicit sum over the three family indices. -/
def sum3 {α : Type*} [Add α] (f : Family → α) : α :=
  f 0 + f 1 + f 2

/-- The Hermitian inner product of columns `i` and `j` of a three-family
matrix. -/
def columnPairing (V : Family → Family → ℂ) (i j : Family) : ℂ :=
  sum3 (fun k => star (V k i) * V k j)

/-- Right unitarity: the columns of `V` are pairwise orthonormal. -/
def ColumnOrthonormal (V : Family → Family → ℂ) : Prop :=
  ∀ i j, columnPairing V i j = if i = j then 1 else 0

/-- Matrix-vector multiplication, expanded in the fixed three-family basis. -/
def applyMatrix (A : Family → Family → ℂ) (x : Family → ℂ)
    (i : Family) : ℂ :=
  A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2

/-- Regrouping `(V D Vᴴ) V` by the diagonal index exposes the column inner
products. -/
theorem spectral_apply_regroup
    (V : Family → Family → ℂ) (d : Family → ℝ)
    (j i : Family) :
    applyMatrix (spectralConjugate V d) (fun k => V k j) i =
      (V i 0 * (d 0 : ℂ)) * columnPairing V 0 j +
      (V i 1 * (d 1 : ℂ)) * columnPairing V 1 j +
      (V i 2 * (d 2 : ℂ)) * columnPairing V 2 j := by
  simp [applyMatrix, spectralConjugate, columnPairing, sum3, sumFamily]
  ring

/-- Spectral amplitude of a vector along column `k` of `V`. -/
def spectralAmplitude (V : Family → Family → ℂ) (x : Family → ℂ)
    (k : Family) : ℂ :=
  sum3 (fun i => star (V i k) * x i)

/-- The action of `V D Vᴴ` is diagonal in the coordinates supplied by
`Vᴴ`: the spectral amplitude in mode `k` is multiplied by `d k`, then
reconstructed through the columns of `V`.  This identity itself needs no
unitarity hypothesis. -/
theorem spectralConjugate_diagonal_action
    (V : Family → Family → ℂ) (d : Family → ℝ)
    (x : Family → ℂ) (i : Family) :
    applyMatrix (spectralConjugate V d) x i =
      applyMatrix V
        (fun k => (d k : ℂ) * spectralAmplitude V x k) i := by
  simp [applyMatrix, spectralConjugate, spectralAmplitude,
    sum3, sumFamily, mul_comm, mul_left_comm, mul_assoc]
  ring

/-- The spectral coordinates of a vector reconstruct it under row
orthonormality.  This is the finite-dimensional identity `V (Vᴴ x) = x`,
written entirely in the fixed three-family coordinate system. -/
theorem applyMatrix_spectralAmplitude_reconstructs
    (V : Family → Family → ℂ) (hRows : IsUnitary V)
    (x : Family → ℂ) (i : Family) :
    applyMatrix V (spectralAmplitude V x) i = x i := by
  have hexpand :
      applyMatrix V (spectralAmplitude V x) i =
        rowPairing V i 0 * x 0 +
          rowPairing V i 1 * x 1 +
          rowPairing V i 2 * x 2 := by
    simp [applyMatrix, spectralAmplitude, sum3, rowPairing]
    ring
  calc
    applyMatrix V (spectralAmplitude V x) i =
        rowPairing V i 0 * x 0 +
          rowPairing V i 1 * x 1 +
          rowPairing V i 2 * x 2 := hexpand
    _ = (if i = 0 then 1 else 0) * x 0 +
          (if i = 1 then 1 else 0) * x 1 +
          (if i = 2 then 1 else 0) * x 2 := by
            rw [hRows i 0, hRows i 1, hRows i 2]
    _ = x i := by
      fin_cases i <;> simp

/-- If the columns are orthonormal, each column is an eigenvector of the
spectral conjugate, with the corresponding real diagonal weight. -/
theorem spectralConjugate_column_eigenvector
    (V : Family → Family → ℂ) (d : Family → ℝ)
    (hV : ColumnOrthonormal V) (j i : Family) :
    applyMatrix (spectralConjugate V d) (fun k => V k j) i =
      V i j * (d j : ℂ) := by
  rw [spectral_apply_regroup]
  have h0 := hV 0 j
  have h1 := hV 1 j
  have h2 := hV 2 j
  rw [h0, h1, h2]
  fin_cases j <;> simp [ColumnOrthonormal, columnPairing] <;> ring

/-- The three columns are linearly independent whenever they are
orthonormal. -/
theorem orthonormal_columns_linear_independent
    (V : Family → Family → ℂ) (hV : ColumnOrthonormal V)
    (c : Family → ℂ)
    (hzero : ∀ k, V k 0 * c 0 + V k 1 * c 1 + V k 2 * c 2 = 0) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
  have hproj (j : Family) :
      columnPairing V j 0 * c 0 +
        columnPairing V j 1 * c 1 +
        columnPairing V j 2 * c 2 = 0 := by
    calc
      columnPairing V j 0 * c 0 +
          columnPairing V j 1 * c 1 +
          columnPairing V j 2 * c 2 =
          sum3 (fun k => star (V k j) *
            (V k 0 * c 0 + V k 1 * c 1 + V k 2 * c 2)) := by
              simp [columnPairing, sum3]
              ring
      _ = 0 := by simp [sum3, hzero]
  have h0 := hproj 0
  have h1 := hproj 1
  have h2 := hproj 2
  rw [hV 0 0, hV 0 1, hV 0 2] at h0
  rw [hV 1 0, hV 1 1, hV 1 2] at h1
  rw [hV 2 0, hV 2 1, hV 2 2] at h2
  simp at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- A matrix with orthonormal columns has unique coordinates in its column
system.  The proof applies the conjugate-transpose projection to an equality
of two column expansions. -/
theorem orthonormal_columns_coordinates_unique
    (V : Family → Family → ℂ) (hCols : ColumnOrthonormal V)
    (c d : Family → ℂ)
    (hEq : ∀ i, applyMatrix V c i = applyMatrix V d i) :
    ∀ j, c j = d j := by
  have hzero (k : Family) :
      V k 0 * (c 0 - d 0) +
        V k 1 * (c 1 - d 1) +
        V k 2 * (c 2 - d 2) = 0 := by
    have hk := hEq k
    simp [applyMatrix] at hk
    linear_combination hk
  have hcoeff := orthonormal_columns_linear_independent V hCols
    (fun j => c j - d j) hzero
  rcases hcoeff with ⟨h0, h1, h2⟩
  rw [sub_eq_zero] at h0 h1 h2
  intro j
  fin_cases j <;> simp [h0, h1, h2]

/-- Squared complex modulus, expressed using real and imaginary coordinates. -/
def complexAbsSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem complexAbsSq_nonneg (z : ℂ) : 0 ≤ complexAbsSq z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The elementary identity `conj(z) * z = |z|²`. -/
theorem star_mul_eq_complexAbsSq (z : ℂ) :
    star z * z = (complexAbsSq z : ℂ) := by
  apply Complex.ext <;> simp [complexAbsSq, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Trace of a three-family matrix in the fixed standard basis. -/
def matrixTrace (A : Family → Family → ℂ) : ℂ :=
  A 0 0 + A 1 1 + A 2 2

/-- Trace of a spectral conjugate is the sum of its eigenweights multiplied
by the squared norms of the corresponding columns. -/
theorem spectralConjugate_trace_column_norms
    (V : Family → Family → ℂ) (d : Family → ℝ) :
    matrixTrace (spectralConjugate V d) =
      (d 0 : ℂ) * columnPairing V 0 0 +
        (d 1 : ℂ) * columnPairing V 1 1 +
        (d 2 : ℂ) * columnPairing V 2 2 := by
  simp only [matrixTrace, spectralConjugate, sumFamily, columnPairing, sum3,
    mul_add, add_mul]
  ring

/-- For an orthonormal column system, the trace of `V D Vᴴ` is the sum of
the three diagonal spectral weights. -/
theorem spectralConjugate_trace
    (V : Family → Family → ℂ) (d : Family → ℝ)
    (hCols : ColumnOrthonormal V) :
    matrixTrace (spectralConjugate V d) =
      ((d 0 + d 1 + d 2 : ℝ) : ℂ) := by
  rw [spectralConjugate_trace_column_norms]
  rw [hCols 0 0, hCols 1 1, hCols 2 2]
  push_cast
  ring

/-- The complex sesquilinear quadratic form associated to a matrix. -/
def matrixQuadraticFormComplex (A : Family → Family → ℂ)
    (x : Family → ℂ) : ℂ :=
  sum3 (fun i => star (x i) *
    (A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2))

/-- The spectral factorization of the quadratic form of `V diag(d) Vᴴ`. -/
def spectralQuadraticFormComplex (V : Family → Family → ℂ)
    (d : Family → ℝ) (x : Family → ℂ) : ℂ :=
  (d 0 : ℂ) * star (spectralAmplitude V x 0) * spectralAmplitude V x 0 +
  (d 1 : ℂ) * star (spectralAmplitude V x 1) * spectralAmplitude V x 1 +
  (d 2 : ℂ) * star (spectralAmplitude V x 2) * spectralAmplitude V x 2

/-- Exact quadratic-form factorization.  No unitarity hypothesis is needed:
`V D Vᴴ` is a Gram-type operator. -/
theorem spectral_quadratic_form_factorization
    (V : Family → Family → ℂ) (d : Family → ℝ) (x : Family → ℂ) :
    matrixQuadraticFormComplex (spectralConjugate V d) x =
      spectralQuadraticFormComplex V d x := by
  simp only [matrixQuadraticFormComplex, spectralQuadraticFormComplex,
    spectralAmplitude, spectralConjugate, sum3, sumFamily,
    star_add, star_mul, star_star, mul_add, add_mul]
  ring

/-- Real quadratic form associated to a complex matrix. -/
def matrixQuadraticForm (A : Family → Family → ℂ)
    (x : Family → ℂ) : ℝ :=
  (matrixQuadraticFormComplex A x).re

/-- Nonnegative spectral energy, written as a sum of real squared moduli. -/
def spectralPositiveEnergy (V : Family → Family → ℂ)
    (d : Family → ℝ) (x : Family → ℂ) : ℝ :=
  d 0 * complexAbsSq (spectralAmplitude V x 0) +
  d 1 * complexAbsSq (spectralAmplitude V x 1) +
  d 2 * complexAbsSq (spectralAmplitude V x 2)

/-- The complex spectral quadratic form is the cast of its real sum of
weighted squared moduli. -/
theorem spectral_quadratic_form_eq_real_energy
    (V : Family → Family → ℂ) (d : Family → ℝ) (x : Family → ℂ) :
    spectralQuadraticFormComplex V d x =
      (spectralPositiveEnergy V d x : ℂ) := by
  simp only [spectralQuadraticFormComplex, spectralPositiveEnergy,
    mul_assoc, star_mul_eq_complexAbsSq]
  push_cast
  ring

/-- Positive semidefiniteness of `V diag(d) Vᴴ` for nonnegative real weights.
This is an exact finite-dimensional quadratic-form theorem. -/
theorem spectralConjugate_positive_semidefinite
    (V : Family → Family → ℂ) (d : Family → ℝ)
    (hd : ∀ k, 0 ≤ d k) :
    ∀ x : Family → ℂ,
      0 ≤ matrixQuadraticForm (spectralConjugate V d) x := by
  intro x
  rw [matrixQuadraticForm]
  rw [spectral_quadratic_form_factorization,
    spectral_quadratic_form_eq_real_energy]
  simp only [Complex.ofReal_re]
  unfold spectralPositiveEnergy
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (hd 0) (complexAbsSq_nonneg _))
      (mul_nonneg (hd 1) (complexAbsSq_nonneg _)))
    (mul_nonneg (hd 2) (complexAbsSq_nonneg _))

/-- The CKM-generated down mass operator is positive semidefinite whenever
its three spectral squared masses are nonnegative. -/
theorem ckm_downMassOperator_positive_semidefinite
    (p : Parameters) (d : Family → ℝ)
    (hd : ∀ k, 0 ≤ d k) :
    ∀ x : Family → ℂ,
      0 ≤ matrixQuadraticForm (downMassOperator p d) x := by
  exact spectralConjugate_positive_semidefinite (matrix p) d hd

/-- The explicit CKM parameterization has orthonormal columns.  This bridges
its independently proved right-unitarity identity to the spectral convention
used in this module. -/
theorem ckm_matrix_columns_orthonormal (p : Parameters) :
    ColumnOrthonormal (matrix p) := by
  intro i j
  have h := Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p i j
  simpa [ColumnOrthonormal, columnPairing, sum3,
    Uroboraeus.Physics.CKM.HasOrthonormalColumns,
    Uroboraeus.Physics.CKM.columnPairing] using h

/-- The explicit CKM matrix is biunitary: both its rows and its columns are
orthonormal. -/
theorem ckm_matrix_biunitary (p : Parameters) :
    Uroboraeus.Physics.CKM.IsUnitary (matrix p) ∧
      ColumnOrthonormal (matrix p) := by
  exact ⟨Uroboraeus.Physics.CKM.matrix_isUnitary p,
    ckm_matrix_columns_orthonormal p⟩

/-- In CKM spectral coordinates the down mass operator acts by multiplying
coordinate `k` by its down-sector spectral mass-squared value `d k`. -/
theorem ckm_downMassOperator_diagonal_action
    (p : Parameters) (d : Family → ℝ)
    (x : Family → ℂ) (i : Family) :
    applyMatrix (downMassOperator p d) x i =
      applyMatrix (matrix p)
        (fun k => (d k : ℂ) * spectralAmplitude (matrix p) x k) i := by
  exact spectralConjugate_diagonal_action (matrix p) d x i

/-- The trace of the CKM-generated down mass operator is the sum of its
three real spectral mass-squared parameters. -/
theorem ckm_downMassOperator_trace
    (p : Parameters) (d : Family → ℝ) :
    matrixTrace (downMassOperator p d) =
      ((d 0 + d 1 + d 2 : ℝ) : ℂ) := by
  exact spectralConjugate_trace (matrix p) d
    (ckm_matrix_columns_orthonormal p)

/-- The CKM columns span the full family space: every vector is reconstructed
from its three conjugate-transpose spectral coordinates. -/
theorem ckm_matrix_coordinates_reconstruct
    (p : Parameters) (x : Family → ℂ) (i : Family) :
    applyMatrix (matrix p) (spectralAmplitude (matrix p) x) i = x i := by
  exact applyMatrix_spectralAmplitude_reconstructs (matrix p)
    (Uroboraeus.Physics.CKM.matrix_isUnitary p) x i

/-- The three CKM columns provide unique coordinates on family space. -/
theorem ckm_matrix_coordinates_unique
    (p : Parameters) (c d : Family → ℂ)
    (hEq : ∀ i, applyMatrix (matrix p) c i =
      applyMatrix (matrix p) d i) :
    ∀ j, c j = d j := by
  exact orthonormal_columns_coordinates_unique (matrix p)
    (ckm_matrix_columns_orthonormal p) c d hEq

/-- General conditional eigenvector statement for the CKM-generated down
mass operator.  The next theorem supplies the explicit parameterization's
column-orthonormality hypothesis automatically. -/
theorem ckm_downMassOperator_column_eigenvector
    (p : Parameters) (d : Family → ℝ)
    (hCols : ColumnOrthonormal (matrix p)) (j i : Family) :
    applyMatrix (downMassOperator p d) (fun k => matrix p k j) i =
      matrix p i j * (d j : ℂ) := by
  exact spectralConjugate_column_eigenvector (matrix p) d hCols j i

/-- The CKM-generated down mass operator has its defining CKM columns as
actual eigenvectors, without a residual unitarity hypothesis. -/
theorem ckm_downMassOperator_column_eigenvector_unconditional
    (p : Parameters) (d : Family → ℝ) (j i : Family) :
    applyMatrix (downMassOperator p d) (fun k => matrix p k j) i =
      matrix p i j * (d j : ℂ) := by
  exact ckm_downMassOperator_column_eigenvector p d
    (ckm_matrix_columns_orthonormal p) j i

#print axioms spectral_apply_regroup
#print axioms spectralConjugate_diagonal_action
#print axioms applyMatrix_spectralAmplitude_reconstructs
#print axioms spectralConjugate_column_eigenvector
#print axioms orthonormal_columns_linear_independent
#print axioms orthonormal_columns_coordinates_unique
#print axioms complexAbsSq_nonneg
#print axioms star_mul_eq_complexAbsSq
#print axioms spectralConjugate_trace_column_norms
#print axioms spectralConjugate_trace
#print axioms spectral_quadratic_form_factorization
#print axioms spectral_quadratic_form_eq_real_energy
#print axioms spectralConjugate_positive_semidefinite
#print axioms ckm_downMassOperator_positive_semidefinite
#print axioms ckm_matrix_columns_orthonormal
#print axioms ckm_matrix_biunitary
#print axioms ckm_downMassOperator_diagonal_action
#print axioms ckm_downMassOperator_trace
#print axioms ckm_matrix_coordinates_reconstruct
#print axioms ckm_matrix_coordinates_unique
#print axioms ckm_downMassOperator_column_eigenvector
#print axioms ckm_downMassOperator_column_eigenvector_unconditional

end Uroboraeus.Physics.Spectral

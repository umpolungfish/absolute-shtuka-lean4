import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPMNS

/-!
# Uroboraeus: spectral determinants, characteristic polynomials, and Newton identities

This module upgrades the eigenvector results for `V diag(d) Vᴴ` to the
standard matrix invariants of the actual operator.  The proof uses the
unitary conjugation implemented by the explicit row/column orthonormality
identities, together with Mathlib's determinant and characteristic-polynomial
conjugation theorems.

The scalar Newton identities are stated independently for three real spectral
weights.  The matrix theorems then identify those spectral expressions with
the determinant, characteristic polynomial, and trace of the square of the
represented family mass operator.
-/

namespace Uroboraeus.Physics.SpectralInvariants

open Uroboraeus.Physics.CKM
open Uroboraeus.Physics.Flavor
open Uroboraeus.Physics.MassMixing
open Uroboraeus.Physics.Spectral
open Uroboraeus.Physics.PMNS

abbrev Family := Fin 3
abbrev FamilyMatrix := Matrix Family Family ℂ

/-- The standard three-index product of two matrices, viewed entrywise. -/
noncomputable def familyMatrixProduct (A B : FamilyMatrix) : FamilyMatrix := A * B

/-- The right-unitarity identity as an equality of Mathlib matrices. -/
theorem rowOrthonormal_matrix_identity
    (V : FamilyMatrix) (hV : Uroboraeus.Physics.CKM.IsUnitary V) :
    V * Matrix.conjTranspose V = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply]
  exact hV i j

/-- The column-unitarity identity as an equality of Mathlib matrices. -/
theorem columnOrthonormal_matrix_identity
    (V : FamilyMatrix)
    (hV : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.conjTranspose V * V = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply]
  exact hV i j

/-- A row- and column-orthonormal matrix, packaged as a matrix unit whose
inverse is its conjugate transpose. -/
noncomputable def unitaryMatrix
    (V : FamilyMatrix)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    FamilyMatrixˣ :=
  { val := V
    inv := Matrix.conjTranspose V
    val_inv := rowOrthonormal_matrix_identity V hRows
    inv_val := columnOrthonormal_matrix_identity V hCols }

/-- The spectral-conjugate operator is exactly the matrix product
`V * diagonal d * Vᴴ`. -/
theorem spectralConjugate_eq_matrixProduct
    (V : FamilyMatrix) (d : Family → ℝ) :
    spectralConjugate V d =
      V * Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V := by
  ext i j
  simp [spectralConjugate, Matrix.mul_apply, Matrix.diagonal,
    Matrix.conjTranspose, Matrix.transpose, sumFamily,
    Fin.sum_univ_succ, mul_assoc, mul_comm, mul_left_comm] <;> ring

/-- The spectral conjugate is a genuine unitary conjugate of its diagonal
spectral matrix whenever both row and column orthonormality hold. -/
theorem spectralConjugate_eq_unitaryConjugate
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    spectralConjugate V d =
      (unitaryMatrix V hRows hCols : FamilyMatrix) *
        Matrix.diagonal (fun k => (d k : ℂ)) *
        (↑((unitaryMatrix V hRows hCols)⁻¹) : FamilyMatrix) := by
  rw [spectralConjugate_eq_matrixProduct]
  rfl

/-- Determinant of the actual spectral-conjugate family operator. -/
theorem spectralConjugate_determinant
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.det (spectralConjugate V d) =
      ∏ k : Family, (d k : ℂ) := by
  rw [spectralConjugate_eq_unitaryConjugate V d hRows hCols]
  rw [Matrix.det_units_conj, Matrix.det_diagonal]

/-- Characteristic polynomial of the actual spectral-conjugate family
operator.  This is a matrix characteristic polynomial, not just a formal
product assigned to the proposed eigenvalues. -/
theorem spectralConjugate_charpoly
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.charpoly (spectralConjugate V d) =
      ∏ k : Family, (Polynomial.X - Polynomial.C (d k : ℂ)) := by
  rw [spectralConjugate_eq_unitaryConjugate V d hRows hCols]
  rw [Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

/-- Regrouping lemma for noncommutative matrix multiplication. -/
private theorem mul_reassoc (A B C D : FamilyMatrix) :
    (A * B) * (C * D) = A * (B * C) * D := by
  rw [mul_assoc A B (C * D), ← mul_assoc B C D, ← mul_assoc A (B * C) D]

/-- The square of the spectral-conjugate operator, taken in the genuine
matrix monoid, is the spectral conjugate of the squared spectral weights. -/
theorem spectralConjugate_square_eq
    (V : FamilyMatrix) (d : Family → ℝ)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    (Matrix.of (spectralConjugate V d) : FamilyMatrix) ^ 2 =
      (Matrix.of (spectralConjugate V (fun k => d k ^ 2)) : FamilyMatrix) := by
  have h1 : (Matrix.of (spectralConjugate V d) : FamilyMatrix)
      = V * Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V := by
    rw [spectralConjugate_eq_matrixProduct]
    rfl
  have h2 : (Matrix.of (spectralConjugate V (fun k => d k ^ 2)) : FamilyMatrix)
      = V * Matrix.diagonal (fun k => ((d k) ^ 2 : ℂ)) * Matrix.conjTranspose V := by
    rw [spectralConjugate_eq_matrixProduct]
    simp only [Complex.ofReal_pow]
    rfl
  rw [h1, h2]
  have hColsM := columnOrthonormal_matrix_identity V hCols
  have hD : Matrix.diagonal (fun k => (d k : ℂ)) *
      Matrix.diagonal (fun k => (d k : ℂ)) =
        Matrix.diagonal (fun k => ((d k) ^ 2 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply,
        pow_two, Complex.ofReal_pow]
  calc
    (V * Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V) ^ 2
        = (V * Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V) *
            (V * Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V) := by
          rw [pow_two]
    _ = V * Matrix.diagonal (fun k => (d k : ℂ)) *
            (Matrix.conjTranspose V * (V * Matrix.diagonal (fun k => (d k : ℂ)))) *
            Matrix.conjTranspose V :=
          mul_reassoc (V * Matrix.diagonal (fun k => (d k : ℂ)))
            (Matrix.conjTranspose V)
            (V * Matrix.diagonal (fun k => (d k : ℂ)))
            (Matrix.conjTranspose V)
    _ = V * Matrix.diagonal (fun k => (d k : ℂ)) *
            ((Matrix.conjTranspose V * V) * Matrix.diagonal (fun k => (d k : ℂ))) *
            Matrix.conjTranspose V := by
          rw [← mul_assoc (Matrix.conjTranspose V) V
            (Matrix.diagonal (fun k => (d k : ℂ)))]
    _ = V * Matrix.diagonal (fun k => (d k : ℂ)) *
            Matrix.diagonal (fun k => (d k : ℂ)) * Matrix.conjTranspose V := by
          rw [hColsM, Matrix.one_mul]
    _ = V * (Matrix.diagonal (fun k => (d k : ℂ)) *
            Matrix.diagonal (fun k => (d k : ℂ))) * Matrix.conjTranspose V := by
          rw [mul_assoc V (Matrix.diagonal (fun k => (d k : ℂ)))
            (Matrix.diagonal (fun k => (d k : ℂ)))]
    _ = V * Matrix.diagonal (fun k => ((d k) ^ 2 : ℂ)) * Matrix.conjTranspose V := by
          rw [hD]

/-- Convert the explicitly ordered family trace into Mathlib's finite sum
trace. -/
theorem matrixTrace_eq_Matrix_trace (A : FamilyMatrix) :
    matrixTrace A = Matrix.trace A := by
  simp [matrixTrace, Matrix.trace, Fin.sum_univ_succ]
  ring

/-- Trace of the square of a unitary spectral conjugate is the second power
sum of its three real spectral weights. -/
theorem spectralConjugate_trace_square
    (V : FamilyMatrix) (d : Family → ℝ)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.trace ((Matrix.of (spectralConjugate V d) : FamilyMatrix) ^ 2) =
      ((d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 : ℝ) : ℂ) := by
  rw [spectralConjugate_square_eq V d hCols, ← matrixTrace_eq_Matrix_trace]
  have hCols' : ColumnOrthonormal V := by
    intro i j
    simpa [Uroboraeus.Physics.Spectral.ColumnOrthonormal,
      Uroboraeus.Physics.Spectral.columnPairing,
      Uroboraeus.Physics.Spectral.sum3,
      Uroboraeus.Physics.CKM.HasOrthonormalColumns,
      Uroboraeus.Physics.CKM.columnPairing] using hCols i j
  simpa only [matrixTrace, Matrix.of_apply] using
    spectralConjugate_trace V (fun k => d k ^ 2) hCols'

/-! ## Scalar spectral invariants and Newton identities -/

/-- First power sum of a three-value spectrum. -/
def firstPowerSum (d : Family → ℝ) : ℝ := d 0 + d 1 + d 2

/-- Second power sum of a three-value spectrum. -/
def secondPowerSum (d : Family → ℝ) : ℝ := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2

/-- Third power sum of a three-value spectrum. -/
def thirdPowerSum (d : Family → ℝ) : ℝ := d 0 ^ 3 + d 1 ^ 3 + d 2 ^ 3

/-- Second elementary symmetric polynomial. -/
def elementarySymmetricTwo (d : Family → ℝ) : ℝ :=
  d 0 * d 1 + d 0 * d 2 + d 1 * d 2

/-- Third elementary symmetric polynomial, i.e. the product of all three
spectral values. -/
def elementarySymmetricThree (d : Family → ℝ) : ℝ := d 0 * d 1 * d 2

/-- First Newton identity: the first power sum is the first elementary
symmetric polynomial. -/
theorem newton_first (d : Family → ℝ) :
    firstPowerSum d = d 0 + d 1 + d 2 := by
  rfl

/-- Second Newton identity for three spectral values. -/
theorem newton_second (d : Family → ℝ) :
    secondPowerSum d =
      firstPowerSum d ^ 2 - 2 * elementarySymmetricTwo d := by
  simp [firstPowerSum, secondPowerSum, elementarySymmetricTwo]
  ring

/-- Third Newton identity for three spectral values. -/
theorem newton_third (d : Family → ℝ) :
    thirdPowerSum d =
      firstPowerSum d * secondPowerSum d -
        elementarySymmetricTwo d * firstPowerSum d +
          3 * elementarySymmetricThree d := by
  simp [firstPowerSum, secondPowerSum, thirdPowerSum,
    elementarySymmetricTwo, elementarySymmetricThree]
  ring

/-- The characteristic polynomial determined by a three-value spectrum. -/
noncomputable def spectralCharacteristicPolynomial (d : Family → ℝ) :
    Polynomial ℂ :=
  ∏ k : Family, (Polynomial.X - Polynomial.C (d k : ℂ))

/-- Expansion of the diagonal spectral characteristic polynomial into its
three elementary symmetric coefficients. -/
theorem spectralCharacteristicPolynomial_expansion (d : Family → ℝ) :
    spectralCharacteristicPolynomial d =
      Polynomial.X ^ 3 -
        Polynomial.C ((firstPowerSum d : ℝ) : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C ((elementarySymmetricTwo d : ℝ) : ℂ) *
          Polynomial.X -
        Polynomial.C ((elementarySymmetricThree d : ℝ) : ℂ) := by
  unfold spectralCharacteristicPolynomial firstPowerSum
    elementarySymmetricTwo elementarySymmetricThree
  simp [Fin.prod_univ_succ]
  push_cast
  ring

/-- The matrix characteristic polynomial is exactly the spectral
characteristic polynomial. -/
theorem spectralConjugate_charpoly_eq_spectralPolynomial
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.charpoly (spectralConjugate V d) =
      spectralCharacteristicPolynomial d := by
  exact spectralConjugate_charpoly V d hRows hCols

/-- The product over the three family indices is the ordinary ordered
three-factor product. -/
theorem familyProduct_eq_explicit (d : Family → ℝ) :
    (∏ k : Family, (d k : ℂ)) = ((d 0 * d 1 * d 2 : ℝ) : ℂ) := by
  simp [Fin.prod_univ_succ]
  push_cast
  ring

/-- The determinant of the mass operator is the third elementary symmetric
polynomial of its spectral values. -/
theorem spectralConjugate_determinant_eq_elementarySymmetricThree
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.det (spectralConjugate V d) =
      ((elementarySymmetricThree d : ℝ) : ℂ) := by
  rw [spectralConjugate_determinant V d hRows hCols, familyProduct_eq_explicit]
  rfl

/-- Explicitly, the determinant is the ordered product of the three spectral
weights. -/
theorem spectralConjugate_determinant_explicit
    (V : FamilyMatrix) (d : Family → ℝ)
    (hRows : Uroboraeus.Physics.CKM.IsUnitary V)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.det (spectralConjugate V d) = ((d 0 * d 1 * d 2 : ℝ) : ℂ) := by
  rw [spectralConjugate_determinant V d hRows hCols]
  exact familyProduct_eq_explicit d

/-- The trace of the square is the second power sum. -/
theorem spectralConjugate_trace_square_eq_secondPowerSum
    (V : FamilyMatrix) (d : Family → ℝ)
    (hCols : Uroboraeus.Physics.CKM.HasOrthonormalColumns V) :
    Matrix.trace ((Matrix.of (spectralConjugate V d) : FamilyMatrix) ^ 2) =
      ((secondPowerSum d : ℝ) : ℂ) := by
  rw [spectralConjugate_trace_square V d hCols]
  simp only [secondPowerSum]

/-! ## CKM and PMNS specializations -/

/-- Determinant of the explicit CKM-generated down-sector mass operator. -/
theorem ckm_downMassOperator_determinant
    (p : Uroboraeus.Physics.CKM.Parameters) (d : Family → ℝ) :
    Matrix.det (downMassOperator p d) = ∏ k : Family, (d k : ℂ) := by
  exact spectralConjugate_determinant (Uroboraeus.Physics.CKM.matrix p) d
    (Uroboraeus.Physics.CKM.matrix_isUnitary p)
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

/-- Characteristic polynomial of the explicit CKM-generated down-sector
mass operator. -/
theorem ckm_downMassOperator_charpoly
    (p : Uroboraeus.Physics.CKM.Parameters) (d : Family → ℝ) :
    Matrix.charpoly (downMassOperator p d) =
      spectralCharacteristicPolynomial d := by
  exact spectralConjugate_charpoly_eq_spectralPolynomial
    (Uroboraeus.Physics.CKM.matrix p) d
    (Uroboraeus.Physics.CKM.matrix_isUnitary p)
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

/-- Trace-square invariant of the explicit CKM-generated down-sector mass
operator. -/
theorem ckm_downMassOperator_trace_square
    (p : Uroboraeus.Physics.CKM.Parameters) (d : Family → ℝ) :
    Matrix.trace ((Matrix.of (downMassOperator p d) : FamilyMatrix) ^ 2) =
      ((secondPowerSum d : ℝ) : ℂ) := by
  exact spectralConjugate_trace_square_eq_secondPowerSum
    (Uroboraeus.Physics.CKM.matrix p) d
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

/-- Determinant of the explicit PMNS-generated neutrino mass-squared
operator. -/
theorem pmns_neutrinoMassSquaredOperator_determinant
    (p : Uroboraeus.Physics.PMNS.Parameters) (mν : Family → ℝ) :
    Matrix.det (neutrinoMassSquaredOperator p mν) =
      ∏ k : Family, (mν k : ℂ) := by
  exact spectralConjugate_determinant (Uroboraeus.Physics.PMNS.matrix p) mν
    (Uroboraeus.Physics.CKM.matrix_isUnitary p)
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

/-- Characteristic polynomial of the explicit PMNS-generated neutrino
mass-squared operator. -/
theorem pmns_neutrinoMassSquaredOperator_charpoly
    (p : Uroboraeus.Physics.PMNS.Parameters) (mν : Family → ℝ) :
    Matrix.charpoly (neutrinoMassSquaredOperator p mν) =
      spectralCharacteristicPolynomial mν := by
  exact spectralConjugate_charpoly_eq_spectralPolynomial
    (Uroboraeus.Physics.PMNS.matrix p) mν
    (Uroboraeus.Physics.CKM.matrix_isUnitary p)
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

/-- Trace-square invariant of the explicit PMNS-generated neutrino
mass-squared operator. -/
theorem pmns_neutrinoMassSquaredOperator_trace_square
    (p : Uroboraeus.Physics.PMNS.Parameters) (mν : Family → ℝ) :
    Matrix.trace ((Matrix.of (neutrinoMassSquaredOperator p mν) : FamilyMatrix) ^ 2) =
      ((secondPowerSum mν : ℝ) : ℂ) := by
  exact spectralConjugate_trace_square_eq_secondPowerSum
    (Uroboraeus.Physics.PMNS.matrix p) mν
    (Uroboraeus.Physics.CKM.matrix_hasOrthonormalColumns p)

#print axioms rowOrthonormal_matrix_identity
#print axioms columnOrthonormal_matrix_identity
#print axioms spectralConjugate_eq_matrixProduct
#print axioms spectralConjugate_eq_unitaryConjugate
#print axioms spectralConjugate_determinant
#print axioms spectralConjugate_charpoly
#print axioms mul_reassoc
#print axioms spectralConjugate_square_eq
#print axioms matrixTrace_eq_Matrix_trace
#print axioms spectralConjugate_trace_square
#print axioms newton_first
#print axioms newton_second
#print axioms newton_third
#print axioms spectralCharacteristicPolynomial_expansion
#print axioms spectralConjugate_charpoly_eq_spectralPolynomial
#print axioms familyProduct_eq_explicit
#print axioms spectralConjugate_determinant_eq_elementarySymmetricThree
#print axioms spectralConjugate_determinant_explicit
#print axioms spectralConjugate_trace_square_eq_secondPowerSum
#print axioms ckm_downMassOperator_determinant
#print axioms ckm_downMassOperator_charpoly
#print axioms ckm_downMassOperator_trace_square
#print axioms pmns_neutrinoMassSquaredOperator_determinant
#print axioms pmns_neutrinoMassSquaredOperator_charpoly
#print axioms pmns_neutrinoMassSquaredOperator_trace_square

end Uroboraeus.Physics.SpectralInvariants

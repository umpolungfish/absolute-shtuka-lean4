import Imscribing.UroboraeusFyzziksDecomp.UroboraeusD3BreakingCoordinates

/-!
# Uroboraeus: general D₃-coordinate CP polynomial for two family mass operators

Every complex 3 x 3 family matrix is represented by two D₃-invariant core
coordinates and the seven irreducible D₃-breaking coordinates from
`UroboraeusD3BreakingCoordinates`.  For a pair of matrices, the commutator
splits into the three terms

  [core₁, breaking₂] + [breaking₁, core₂] + [breaking₁, breaking₂],

because the two D₃-invariant cores commute.  The cubic trace of this sum is
the general degree-six CP polynomial in the two sets of coordinates.

The module also proves a stronger degeneracy obstruction: if either mass
operator is D₃-invariant, its commutator-cube trace with every partner is
zero.  The native one-parameter CP witness is recovered by specializing the
general coordinate polynomial to the already constructed native matrices.
-/

namespace Uroboraeus
namespace Physics
namespace D3GeneralCP

open Matrix
open D3BreakingCoordinates
open D3InvariantMasses
open NativeCPMixing

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- Complete coordinates of a complex family matrix: the two invariant
coordinates and its seven irreducible D₃-breaking coordinates. -/
structure D3MassCoordinates where
  invariantDiagonal : ℂ
  invariantOffDiagonal : ℂ
  breaking : D3BreakingCoordinates

/-- The invariant core belonging to a coordinate tuple. -/
def d3CoordinatesCorePart (c : D3MassCoordinates) : FamilyMatrix :=
  d3InvariantNormalForm c.invariantDiagonal c.invariantOffDiagonal

/-- The irreducibly reconstructed D₃-breaking part. -/
noncomputable def d3CoordinatesBreakingPart (c : D3MassCoordinates) : FamilyMatrix :=
  d3BreakingMatrixOfCoordinates c.breaking

/-- Reconstruct the full family matrix from all nine complex coordinates. -/
noncomputable def d3MassMatrixOfCoordinates (c : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesCorePart c + d3CoordinatesBreakingPart c

/-- Extract all nine coordinates from a family matrix. -/
noncomputable def d3MassCoordinatesOf (A : FamilyMatrix) : D3MassCoordinates where
  invariantDiagonal := d3AverageDiagonal A
  invariantOffDiagonal := d3AverageOffDiagonal A
  breaking := d3BreakingCoordinatesOf A

/-- The two invariant coordinates and seven breaking coordinates reconstruct
every complex 3 x 3 family matrix exactly. -/
theorem d3MassMatrixOfCoordinates_d3MassCoordinatesOf (A : FamilyMatrix) :
    d3MassMatrixOfCoordinates (d3MassCoordinatesOf A) = A := by
  change d3InvariantNormalForm (d3AverageDiagonal A)
      (d3AverageOffDiagonal A) +
      d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) = A
  rw [← d3InvariantAverage_eq_normalForm A]
  exact (d3BreakingCoordinates_decomposition A).symm

/-- The first coordinate commutator: invariant core of the first mass
operator against the breaking part of the second. -/
noncomputable def d3CoordinateCoreBreaking (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesCorePart x * d3CoordinatesBreakingPart y -
    d3CoordinatesBreakingPart y * d3CoordinatesCorePart x

/-- The second coordinate commutator: breaking part of the first mass
operator against the invariant core of the second. -/
noncomputable def d3CoordinateBreakingCore (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesBreakingPart x * d3CoordinatesCorePart y -
    d3CoordinatesCorePart y * d3CoordinatesBreakingPart x

/-- The third coordinate commutator: interaction of the two D₃-breaking
remainders. -/
noncomputable def d3CoordinateBreakingBreaking (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinatesBreakingPart x * d3CoordinatesBreakingPart y -
    d3CoordinatesBreakingPart y * d3CoordinatesBreakingPart x

/-- The full commutator expressed in the three coordinate-level interaction
components. -/
noncomputable def d3CoordinateCommutatorComponents (x y : D3MassCoordinates) : FamilyMatrix :=
  d3CoordinateCoreBreaking x y +
    d3CoordinateBreakingCore x y +
    d3CoordinateBreakingBreaking x y

/-- The exact commutator decomposition in irreducible D₃ coordinates.  There
is no core-core term because the invariant core algebra is commutative. -/
theorem d3MassCommutator_eq_coordinateComponents
    (x y : D3MassCoordinates) :
    d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
      d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x =
    d3CoordinateCommutatorComponents x y := by
  unfold d3MassMatrixOfCoordinates d3CoordinateCommutatorComponents
    d3CoordinateCoreBreaking d3CoordinateBreakingCore
    d3CoordinateBreakingBreaking d3CoordinatesCorePart
    d3CoordinatesBreakingPart
  rw [D3InvariantMasses.commutator_add_add]
  rw [d3InvariantNormalForm_mul_comm]
  simp

/-- General two-mass CP polynomial in the full D₃ coordinate data.  Each
coordinate matrix is affine-linear in its two core scalars and seven
irreducible breaking coordinates; the commutator is bilinear and this cubic
trace is therefore a degree-six polynomial in the pair of coordinate tuples. -/
noncomputable def d3CoordinateCPPolynomial (x y : D3MassCoordinates) : ℂ :=
  let K := d3CoordinateCommutatorComponents x y
  Matrix.trace (K * K * K)

/-- The coordinate polynomial is exactly the cubic trace of the commutator of
the reconstructed mass operators. -/
theorem d3CoordinateCPPolynomial_eq_massCommutatorTrace
    (x y : D3MassCoordinates) :
    d3CoordinateCPPolynomial x y =
      Matrix.trace
        ((d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x) *
         (d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x) *
         (d3MassMatrixOfCoordinates x * d3MassMatrixOfCoordinates y -
          d3MassMatrixOfCoordinates y * d3MassMatrixOfCoordinates x)) := by
  rw [d3MassCommutator_eq_coordinateComponents]
  rfl

/-- The coordinate polynomial is displayed as the cubic contraction of its
three bilinear interaction components. -/
theorem d3CoordinateCPPolynomial_eq_three_component_contraction
    (x y : D3MassCoordinates) :
    d3CoordinateCPPolynomial x y =
      Matrix.trace
        ((d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y) *
         (d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y) *
         (d3CoordinateCoreBreaking x y +
          d3CoordinateBreakingCore x y +
          d3CoordinateBreakingBreaking x y)) := rfl

/-! ### The D₃-degeneracy obstruction -/

/-- Entrywise description of the invariant normal form. -/
private theorem d3InvariantNormalForm_apply (a b : ℂ) (i j : FamilyIndex) :
    d3InvariantNormalForm a b i j = if i = j then a else b := by
  fin_cases i <;> fin_cases j <;>
    simp [d3InvariantNormalForm, Matrix.of_apply]

/-- Triple-sum factorization with the index slots in k, j, i order. -/
private theorem sum3gen (f g h : FamilyIndex → ℂ) :
    ∑ i : FamilyIndex, ∑ j : FamilyIndex, ∑ k : FamilyIndex,
      f k * g j * h i = (∑ i, h i) * ((∑ j, g j) * (∑ k, f k)) := by
  simp only [mul_assoc, mul_comm, mul_left_comm, ← Finset.sum_mul]

private theorem unit3 : ∑ i : FamilyIndex, (1 : ℂ) = 3 := by
  simp

/-- The degree-three homogeneous cancellation behind the degeneracy
obstruction: the expansion of the triple contraction carries the column-sum /
row-sum asymmetry only through terms that vanish when the total sums agree. -/
private theorem triple_zero (s r : FamilyIndex → ℂ)
    (hT : (∑ i, s i) = (∑ i, r i)) :
    ∑ i : FamilyIndex, ∑ j : FamilyIndex, ∑ k : FamilyIndex,
      (s k - r i) * (s j - r k) * (s i - r j) = 0 := by
  have hp : ∀ i j k : FamilyIndex,
      (s k - r i) * (s j - r k) * (s i - r j)
        = (s k) * (s j) * (s i)
          - (s k) * (s j * r j) * (1 : ℂ)
          - (s k * r k) * (1 : ℂ) * (s i)
          + (s k * r k) * (r j) * (1 : ℂ)
          - (1 : ℂ) * (s j) * (r i * s i)
          + (1 : ℂ) * (s j * r j) * (r i)
          + (r k) * (1 : ℂ) * (r i * s i)
          - (r k) * (r j) * (r i) := by
    intro i j k
    ring
  simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum3gen, unit3]
  rw [hT]
  ring

/-- Cubing the scalar weight factors out of the triple contraction. -/
private theorem commutatorCubeCore (s r : FamilyIndex → ℂ) (c : ℂ)
    (hT : (∑ i, s i) = (∑ i, r i)) :
    ∑ i : FamilyIndex, ∑ j : FamilyIndex, ∑ k : FamilyIndex,
      (c * (s k - r i) * (c * (s j - r k))) * (c * (s i - r j)) = 0 := by
  have hp : ∀ i j k : FamilyIndex,
      (c * (s k - r i) * (c * (s j - r k))) * (c * (s i - r j))
        = c^3 * ((s k - r i) * (s j - r k) * (s i - r j)) := by
    intro i j k
    ring
  simp only [hp, ← Finset.mul_sum]
  rw [triple_zero s r hT]
  ring

/-- A D₃-invariant normal form has a repeated eigenspace: its commutator-cube
trace with any complex family matrix vanishes.  This is purely algebraic and
does not require Hermiticity of the partner. -/
theorem d3InvariantNormalForm_commutatorCubeTrace_left
    (a b : ℂ) (B : FamilyMatrix) :
    Matrix.trace
      ((d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b) *
       (d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b) *
       (d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b)) = 0 := by
  set C := d3InvariantNormalForm a b * B - B * d3InvariantNormalForm a b with hCdef
  set s : FamilyIndex → ℂ := fun j => ∑ k, B k j with hsdef
  set r : FamilyIndex → ℂ := fun i => ∑ k, B i k with hrdef
  have hT : (∑ i, s i) = (∑ i, r i) := by
    simp only [hsdef, hrdef]
    rw [Finset.sum_comm]
  have hNB : ∀ i j : FamilyIndex,
      (d3InvariantNormalForm a b * B) i j
        = a * B i j + b * ((∑ k, B k j) - B i j) := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [d3InvariantNormalForm_apply, mul_ite, Finset.sum_ite]
    have hfn : ∀ k : FamilyIndex,
        (if i = k then (a : ℂ) else b) * B k j
          = b * B k j + (if i = k then (a - b) * B k j else 0) := by
      intro k
      by_cases h : i = k <;> simp [h] <;> ring
    rw [Finset.sum_congr rfl (fun k _ => hfn k), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
    ring
  have hBN : ∀ i j : FamilyIndex,
      (B * d3InvariantNormalForm a b) i j
        = a * B i j + b * ((∑ k, B i k) - B i j) := by
    intro i j
    rw [Matrix.mul_apply]
    have hcomm : ∀ k : FamilyIndex,
        B i k * d3InvariantNormalForm a b k j
          = d3InvariantNormalForm a b k j * B i k := fun k => mul_comm _ _
    rw [Finset.sum_congr rfl (fun k _ => hcomm k)]
    simp only [d3InvariantNormalForm_apply, mul_ite, Finset.sum_ite]
    have hfn : ∀ k : FamilyIndex,
        (if k = j then (a : ℂ) else b) * B i k
          = b * B i k + (if k = j then (a - b) * B i k else 0) := by
      intro k
      by_cases h : k = j <;> simp [h] <;> ring
    rw [Finset.sum_congr rfl (fun k _ => hfn k), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
    ring
  have hC : ∀ i j : FamilyIndex, C i j = b * (s j - r i) := by
    intro i j
    rw [hCdef, Matrix.sub_apply, hNB, hBN]
    simp only [hsdef, hrdef]
    ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hC,
    Finset.sum_mul]
  exact commutatorCubeCore s r b hT

/-- The same repeated-eigenspace obstruction when the D₃-invariant matrix is
the second member of the pair. -/
theorem d3InvariantNormalForm_commutatorCubeTrace_right
    (a b : ℂ) (A : FamilyMatrix) :
    Matrix.trace
      ((A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
       (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
       (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A)) = 0 := by
  have h0 : A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A
      = -(d3InvariantNormalForm a b * A - A * d3InvariantNormalForm a b) := by
    abel
  have hcube : ∀ X : FamilyMatrix, (-X) * (-X) * (-X) = -(X * X * X) := by
    intro X
    simp [neg_mul, mul_neg]
  have hneg : (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
        (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A) *
        (A * d3InvariantNormalForm a b - d3InvariantNormalForm a b * A)
      = -((d3InvariantNormalForm a b * A - A * d3InvariantNormalForm a b) *
        (d3InvariantNormalForm a b * A - A * d3InvariantNormalForm a b) *
        (d3InvariantNormalForm a b * A - A * d3InvariantNormalForm a b)) := by
    rw [h0]
    exact hcube _
  rw [hneg, Matrix.trace_neg, d3InvariantNormalForm_commutatorCubeTrace_left]
  ring

/-- If the first mass operator is fixed by D₃, its cubic commutator trace with
every partner vanishes. -/
theorem d3InvariantFirst_commutatorCubeTrace_eq_zero
    (A B : FamilyMatrix) (hA : IsD3InvariantMatrix A) :
    Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) = 0 := by
  rw [d3InvariantMatrix_eq_normalForm A hA]
  exact d3InvariantNormalForm_commutatorCubeTrace_left
    (d3AverageDiagonal A) (d3AverageOffDiagonal A) B

/-- If the second mass operator is fixed by D₃, its cubic commutator trace
with every partner vanishes. -/
theorem d3InvariantSecond_commutatorCubeTrace_eq_zero
    (A B : FamilyMatrix) (hB : IsD3InvariantMatrix B) :
    Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) = 0 := by
  rw [d3InvariantMatrix_eq_normalForm B hB]
  exact d3InvariantNormalForm_commutatorCubeTrace_right
    (d3AverageDiagonal B) (d3AverageOffDiagonal B) A

/-- A nonzero commutator-cube trace forces both mass operators to break D₃.
This is the general algebraic obstruction underlying the native CP witness. -/
theorem nonzero_commutatorCubeTrace_forces_both_D3_breaking
    (A B : FamilyMatrix)
    (htrace : Matrix.trace ((A * B - B * A) * (A * B - B * A) *
      (A * B - B * A)) ≠ 0) :
    ¬ IsD3InvariantMatrix A ∧ ¬ IsD3InvariantMatrix B := by
  constructor
  · intro hA
    exact htrace (d3InvariantFirst_commutatorCubeTrace_eq_zero A B hA)
  · intro hB
    exact htrace (d3InvariantSecond_commutatorCubeTrace_eq_zero A B hB)

/-! ### Native CP witness as a specialization of the general polynomial -/

/-- Complete D₃ coordinates of the native up-sector mass-squared matrix. -/
noncomputable def nativeUpMassCoordinates : D3MassCoordinates :=
  d3MassCoordinatesOf cpUpMassSquared

/-- Complete D₃ coordinates of the native down-sector mass-squared matrix. -/
noncomputable def nativeDownMassCoordinates (k : ℝ) : D3MassCoordinates :=
  d3MassCoordinatesOf (cpDownMassSquared k)

set_option maxHeartbeats 1000000 in
/-- The explicit native commutator matrix agrees with the commutator of the
closed-form up/down mass-squared matrices. -/
theorem cpMassCommutatorMatrix_eq_explicitMassMatrices (k : ℝ) :
    cpMassCommutatorMatrix k =
      cpUpMassSquared * cpDownMassSquared k -
        cpDownMassSquared k * cpUpMassSquared := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cpMassCommutatorMatrix, cpUpMassSquared, cpDownMassSquared,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> push_cast <;> ring

/-- The established native one-parameter CP trace is exactly the general
D₃-coordinate polynomial evaluated on its extracted up/down mass coordinates. -/
theorem nativeCPTrace_eq_d3CoordinateCPPolynomial (k : ℝ) :
    nativeCPTrace k =
      d3CoordinateCPPolynomial nativeUpMassCoordinates
        (nativeDownMassCoordinates k) := by
  have hUp :
      d3MassMatrixOfCoordinates nativeUpMassCoordinates = cpUpMassSquared := by
    simpa [nativeUpMassCoordinates] using
      d3MassMatrixOfCoordinates_d3MassCoordinatesOf cpUpMassSquared
  have hDown :
      d3MassMatrixOfCoordinates (nativeDownMassCoordinates k) =
        cpDownMassSquared k := by
    simpa [nativeDownMassCoordinates] using
      d3MassMatrixOfCoordinates_d3MassCoordinatesOf (cpDownMassSquared k)
  unfold nativeCPTrace
  rw [cpMassCommutator_eq,
    cpMassCommutatorMatrix_eq_explicitMassMatrices]
  rw [← hUp, ← hDown]
  rw [← d3CoordinateCPPolynomial_eq_massCommutatorTrace]

/-- The general coordinate polynomial recovers the exact native factorization
on the chosen one-parameter slice. -/
theorem nativeD3CoordinateCPPolynomial_eq_signCoordinate (k : ℝ) :
    d3CoordinateCPPolynomial nativeUpMassCoordinates
      (nativeDownMassCoordinates k) =
      (2511 : ℂ) / 64 *
        ((d3BreakingCoordinatesOf (cpDownMassSquared k)).sign)^3 *
        ((9 : ℂ) / 8 *
          (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign^2 +
          (3 * Complex.I / 4) *
            (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign + 35) := by
  rw [← nativeCPTrace_eq_d3CoordinateCPPolynomial,
    nativeCPTrace_eq_downD3SignCoordinate]

/-- At the native witness, the fully general D₃-coordinate polynomial equals
`-2976 i`. -/
theorem nativeD3CoordinateCPPolynomial_at_witness :
    d3CoordinateCPPolynomial nativeUpMassCoordinates
      (nativeDownMassCoordinates (-1)) = -2976 * Complex.I := by
  rw [← nativeCPTrace_eq_d3CoordinateCPPolynomial]
  exact nativeCPTrace_at_minus_one

#print axioms d3MassMatrixOfCoordinates_d3MassCoordinatesOf
#print axioms d3MassCommutator_eq_coordinateComponents
#print axioms d3CoordinateCPPolynomial_eq_massCommutatorTrace
#print axioms d3CoordinateCPPolynomial_eq_three_component_contraction
#print axioms d3InvariantNormalForm_apply
#print axioms sum3gen
#print axioms unit3
#print axioms triple_zero
#print axioms commutatorCubeCore
#print axioms d3InvariantNormalForm_commutatorCubeTrace_left
#print axioms d3InvariantNormalForm_commutatorCubeTrace_right
#print axioms d3InvariantFirst_commutatorCubeTrace_eq_zero
#print axioms d3InvariantSecond_commutatorCubeTrace_eq_zero
#print axioms nonzero_commutatorCubeTrace_forces_both_D3_breaking
#print axioms cpMassCommutatorMatrix_eq_explicitMassMatrices
#print axioms nativeCPTrace_eq_d3CoordinateCPPolynomial
#print axioms nativeD3CoordinateCPPolynomial_eq_signCoordinate
#print axioms nativeD3CoordinateCPPolynomial_at_witness

end D3GeneralCP
end Physics
end Uroboraeus

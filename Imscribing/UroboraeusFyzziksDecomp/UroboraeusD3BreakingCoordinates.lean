import Imscribing.UroboraeusFyzziksDecomp.UroboraeusD3InvariantMasses

/-!
# Uroboraeus: irreducible coordinates of D₃-breaking family mass operators

The D₃-conjugation representation on 3 x 3 family matrices splits as
`1^⊕2 ⊕ 1' ⊕ 2^⊕3`.  This module gives explicit coordinates for the
seven-dimensional complement of the invariant core:

* a traceless diagonal doublet;
* a symmetric edge-pair doublet;
* an alternating edge-pair doublet, carrying the sign-twisted standard action;
* one scalar sign coordinate.

The three zero-sum triples are two-dimensional.  The coordinate map is
reconstructive, so these are coordinates and not merely selected observables.
For the native CP slice, all coordinates of the up/down D₃-breaking mass
remainders are evaluated, and the CP-odd cubic trace is rewritten directly in
the down-sector sign coordinate.
-/

namespace Uroboraeus
namespace Physics
namespace D3BreakingCoordinates

open Matrix
open NativeD3CP
open D3InvariantMasses
open NativeCPMixing

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- A coordinate vector in the two-dimensional sum-zero standard module. -/
abbrev D3Doublet :=
  { x : FamilyIndex → ℂ // x 0 + x 1 + x 2 = 0 }

/-- A zero-sum three-vector is determined freely by its first two entries. -/
def d3DoubletEquivPair : D3Doublet ≃ (ℂ × ℂ) where
  toFun x := (x.val 0, x.val 1)
  invFun p := ⟨fun i =>
    if i = 0 then p.1 else if i = 1 then p.2 else -(p.1 + p.2), by
      simp <;> ring⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    fin_cases i
    · simp
    · simp
    · have hx := x.property
      simp at hx
      simp
      linear_combination -hx
  right_inv := by
    intro p
    cases p
    rfl

/-- The cyclic action on a zero-sum family doublet. -/
def d3DoubletCycle (x : D3Doublet) : D3Doublet :=
  ⟨fun i => x.val (d3Next i), by
    simp [d3Next]
    linear_combination x.property⟩

/-- The reflection action on a zero-sum family doublet. -/
def d3DoubletReflect (x : D3Doublet) : D3Doublet :=
  ⟨fun i => x.val (d3Swap i), by
    simp [d3Swap]
    linear_combination x.property⟩

/-- The intertwiner `R - R²` on the sum-zero plane.  It commutes with the
rotation and anticommutes with the reflection, identifying the sign-twisted
standard doublet with the ordinary standard doublet. -/
def d3DoubletJ (x : D3Doublet) : D3Doublet :=
  ⟨fun i => x.val (d3Next i) - x.val (d3Next2 i), by
    simp [d3Next, d3Next2]⟩

theorem d3DoubletJ_commutes_with_cycle (x : D3Doublet) :
    d3DoubletJ (d3DoubletCycle x) =
      d3DoubletCycle (d3DoubletJ x) := by
  apply Subtype.ext
  funext i
  fin_cases i <;>
    simp [d3DoubletJ, d3DoubletCycle, d3Next, d3Next2]

theorem d3DoubletJ_anticommutes_with_reflection (x : D3Doublet) :
    (d3DoubletJ (d3DoubletReflect x)).val =
      fun i => -(d3DoubletJ x).val (d3Swap i) := by
  funext i
  fin_cases i <;>
    simp [d3DoubletJ, d3DoubletReflect, d3Swap, d3Next, d3Next2]

theorem d3DoubletJ_squared (x : D3Doublet) :
    (d3DoubletJ (d3DoubletJ x)).val = fun i => -3 * x.val i := by
  funext i
  fin_cases i <;>
    simp [d3DoubletJ, d3Next, d3Next2] <;>
    linear_combination x.property

/-- The seven D₃-breaking coordinates: three standard doublets and one sign
scalar.  The third doublet carries the sign-twisted standard action. -/
structure D3BreakingCoordinates where
  diagonal : D3Doublet
  symmetricEdge : D3Doublet
  alternatingEdge : D3Doublet
  sign : ℂ

/-- Diagonal deviation from the invariant-core diagonal mean. -/
noncomputable def d3DiagonalDoubletCoord (A : FamilyMatrix) : FamilyIndex → ℂ :=
  fun i => A i i - d3AverageDiagonal A

/-- Sum of the two matrix entries on the oriented edge opposite vertex `i`.
The orientation is `(next i, next² i)`. -/
def d3SymmetricEdgeRaw (A : FamilyMatrix) (i : FamilyIndex) : ℂ :=
  A (d3Next i) (d3Next2 i) + A (d3Next2 i) (d3Next i)

/-- Difference of the two matrix entries on the oriented edge opposite
vertex `i`. -/
def d3AlternatingEdgeRaw (A : FamilyMatrix) (i : FamilyIndex) : ℂ :=
  A (d3Next i) (d3Next2 i) - A (d3Next2 i) (d3Next i)

/-- Mean of the three symmetric edge-pair coordinates. -/
noncomputable def d3SymmetricEdgeMean (A : FamilyMatrix) : ℂ :=
  (d3SymmetricEdgeRaw A 0 + d3SymmetricEdgeRaw A 1 +
    d3SymmetricEdgeRaw A 2) / 3

/-- The symmetric edge-pair standard doublet. -/
noncomputable def d3SymmetricEdgeDoubletCoord (A : FamilyMatrix) : FamilyIndex → ℂ :=
  fun i => d3SymmetricEdgeRaw A i - d3SymmetricEdgeMean A

/-- The scalar sign-isotypic coordinate.  The factor `1/6` is chosen so the
corresponding sign matrix has entries `(+q,-q)` on each oriented edge pair. -/
noncomputable def d3SignScalarCoord (A : FamilyMatrix) : ℂ :=
  (d3AlternatingEdgeRaw A 0 + d3AlternatingEdgeRaw A 1 +
    d3AlternatingEdgeRaw A 2) / 6

/-- The alternating edge-pair standard doublet after removing its sign
component. -/
noncomputable def d3AlternatingEdgeDoubletCoord (A : FamilyMatrix) : FamilyIndex → ℂ :=
  fun i => d3AlternatingEdgeRaw A i - 2 * d3SignScalarCoord A

/-- The diagonal coordinates have zero sum. -/
theorem d3DiagonalDoubletCoord_sum (A : FamilyMatrix) :
    d3DiagonalDoubletCoord A 0 + d3DiagonalDoubletCoord A 1 +
      d3DiagonalDoubletCoord A 2 = 0 := by
  simp [d3DiagonalDoubletCoord, d3AverageDiagonal]
  ring

/-- The symmetric-edge doublet coordinates have zero sum. -/
theorem d3SymmetricEdgeDoubletCoord_sum (A : FamilyMatrix) :
    d3SymmetricEdgeDoubletCoord A 0 +
      d3SymmetricEdgeDoubletCoord A 1 +
      d3SymmetricEdgeDoubletCoord A 2 = 0 := by
  simp [d3SymmetricEdgeDoubletCoord, d3SymmetricEdgeMean,
    d3SymmetricEdgeRaw, d3Next, d3Next2]
  ring

/-- The alternating-edge doublet coordinates have zero sum. -/
theorem d3AlternatingEdgeDoubletCoord_sum (A : FamilyMatrix) :
    d3AlternatingEdgeDoubletCoord A 0 +
      d3AlternatingEdgeDoubletCoord A 1 +
      d3AlternatingEdgeDoubletCoord A 2 = 0 := by
  simp [d3AlternatingEdgeDoubletCoord, d3SignScalarCoord,
    d3AlternatingEdgeRaw, d3Next, d3Next2]
  ring

/-- The symmetric edge-pair mean is twice the invariant off-diagonal
coordinate. -/
theorem d3SymmetricEdgeMean_eq_two_invariantOffDiagonal (A : FamilyMatrix) :
    d3SymmetricEdgeMean A = 2 * d3AverageOffDiagonal A := by
  simp [d3SymmetricEdgeMean, d3SymmetricEdgeRaw,
    d3AverageOffDiagonal, d3Next, d3Next2]
  ring

/-- The sign scalar is exactly the coefficient of the sign-isotypic
Reynolds projection. -/
theorem d3SignAverage_eq_signMatrix (A : FamilyMatrix) :
    d3SignAverage A =
      !![0, d3SignScalarCoord A, -d3SignScalarCoord A;
        -d3SignScalarCoord A, 0, d3SignScalarCoord A;
        d3SignScalarCoord A, -d3SignScalarCoord A, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3SignAverage, d3SignScalarCoord,
      d3AlternatingEdgeRaw, d3Conjugate, d3Next, d3Swap,
      d3Next2, d3NextAfterSwap, d3Next2AfterSwap] <;> ring

/-- Extract the three doublets and the sign scalar from a family matrix.
The invariant two-scalar component is intentionally omitted. -/
noncomputable def d3BreakingCoordinatesOf (A : FamilyMatrix) : D3BreakingCoordinates where
  diagonal := ⟨d3DiagonalDoubletCoord A, d3DiagonalDoubletCoord_sum A⟩
  symmetricEdge :=
    ⟨d3SymmetricEdgeDoubletCoord A, d3SymmetricEdgeDoubletCoord_sum A⟩
  alternatingEdge :=
    ⟨d3AlternatingEdgeDoubletCoord A,
      d3AlternatingEdgeDoubletCoord_sum A⟩
  sign := d3SignScalarCoord A

/-- Reconstruct the D₃-breaking matrix from its three doublets and sign
coordinate.  The invariant core is not included in this matrix. -/
noncomputable def d3BreakingMatrixOfCoordinates (c : D3BreakingCoordinates) :
    FamilyMatrix := fun i j =>
  if i = j then c.diagonal.val i
  else if j = d3Next i then
    (c.symmetricEdge.val (d3Next2 i) +
      c.alternatingEdge.val (d3Next2 i)) / 2 + c.sign
  else
    (c.symmetricEdge.val (d3Next2 j) -
      c.alternatingEdge.val (d3Next2 j)) / 2 - c.sign

/-- Exact reconstruction: subtracting the Reynolds-invariant core leaves
precisely the matrix reconstructed from the seven irreducible coordinates. -/
theorem d3BreakingCoordinates_reconstruct (A : FamilyMatrix) :
    A - d3InvariantAverage A =
      d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) := by
  rw [d3InvariantAverage_eq_normalForm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3BreakingMatrixOfCoordinates, d3BreakingCoordinatesOf,
      d3DiagonalDoubletCoord, d3SymmetricEdgeDoubletCoord,
      d3SymmetricEdgeRaw, d3SymmetricEdgeMean,
      d3AlternatingEdgeDoubletCoord, d3AlternatingEdgeRaw,
      d3SignScalarCoord, d3AverageDiagonal, d3AverageOffDiagonal,
      d3InvariantNormalForm, d3Next, d3Next2] <;> ring

/-- The whole family matrix is the sum of its invariant core and its
irreducibly reconstructed D₃-breaking remainder. -/
theorem d3BreakingCoordinates_decomposition (A : FamilyMatrix) :
    A = d3InvariantAverage A +
      d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) := by
  calc
    A = (A - d3InvariantAverage A) + d3InvariantAverage A := by
      ext i j
      simp
    _ = d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) +
        d3InvariantAverage A := by rw [d3BreakingCoordinates_reconstruct]
    _ = d3InvariantAverage A +
        d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) := by
      exact add_comm _ _

/-- The invariant core's two scalar coordinates together with the seven
breaking coordinates determine the full 3 x 3 family matrix uniquely. -/
theorem d3CompleteCoordinates_ext {A B : FamilyMatrix}
    (hdiag : d3AverageDiagonal A = d3AverageDiagonal B)
    (hoff : d3AverageOffDiagonal A = d3AverageOffDiagonal B)
    (hbreak : d3BreakingCoordinatesOf A = d3BreakingCoordinatesOf B) :
    A = B := by
  have hcore : d3InvariantAverage A = d3InvariantAverage B := by
    calc
      d3InvariantAverage A =
          d3InvariantNormalForm (d3AverageDiagonal A)
            (d3AverageOffDiagonal A) := d3InvariantAverage_eq_normalForm A
      _ = d3InvariantNormalForm (d3AverageDiagonal B)
            (d3AverageOffDiagonal B) := by rw [hdiag, hoff]
      _ = d3InvariantAverage B :=
        (d3InvariantAverage_eq_normalForm B).symm
  calc
    A = d3InvariantAverage A +
        d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf A) :=
      d3BreakingCoordinates_decomposition A
    _ = d3InvariantAverage B +
        d3BreakingMatrixOfCoordinates (d3BreakingCoordinatesOf B) := by
      rw [hcore, hbreak]
    _ = B := (d3BreakingCoordinates_decomposition B).symm

/-! ### D₃ transformation laws of the coordinates -/

/-- The diagonal doublet transforms by the ordinary permutation action under
the cycle. -/
theorem d3DiagonalDoublet_rotation (A : FamilyMatrix) :
    d3DiagonalDoubletCoord (d3Conjugate d3Next A) =
      fun i => d3DiagonalDoubletCoord A (d3Next i) := by
  funext i
  fin_cases i <;>
    simp [d3DiagonalDoubletCoord, d3AverageDiagonal,
      d3Conjugate, d3Next, d3Next2] <;> ring

/-- The diagonal doublet transforms by the ordinary permutation action under
the reflection. -/
theorem d3DiagonalDoublet_reflection (A : FamilyMatrix) :
    d3DiagonalDoubletCoord (d3Conjugate d3Swap A) =
      fun i => d3DiagonalDoubletCoord A (d3Swap i) := by
  funext i
  fin_cases i <;>
    simp [d3DiagonalDoubletCoord, d3AverageDiagonal,
      d3Conjugate, d3Swap, d3Next, d3Next2] <;> ring

/-- The symmetric-edge doublet transforms as the standard doublet under the
cycle. -/
theorem d3SymmetricEdgeDoublet_rotation (A : FamilyMatrix) :
    d3SymmetricEdgeDoubletCoord (d3Conjugate d3Next A) =
      fun i => d3SymmetricEdgeDoubletCoord A (d3Next i) := by
  funext i
  fin_cases i <;>
    simp [d3SymmetricEdgeDoubletCoord, d3SymmetricEdgeMean,
      d3SymmetricEdgeRaw, d3Conjugate, d3Next, d3Next2] <;> ring

/-- The symmetric-edge doublet transforms as the standard doublet under the
reflection. -/
theorem d3SymmetricEdgeDoublet_reflection (A : FamilyMatrix) :
    d3SymmetricEdgeDoubletCoord (d3Conjugate d3Swap A) =
      fun i => d3SymmetricEdgeDoubletCoord A (d3Swap i) := by
  funext i
  fin_cases i <;>
    simp [d3SymmetricEdgeDoubletCoord, d3SymmetricEdgeMean,
      d3SymmetricEdgeRaw, d3Conjugate, d3Swap, d3Next, d3Next2] <;> ring

/-- The alternating-edge doublet rotates by the standard cyclic action. -/
theorem d3AlternatingEdgeDoublet_rotation (A : FamilyMatrix) :
    d3AlternatingEdgeDoubletCoord (d3Conjugate d3Next A) =
      fun i => d3AlternatingEdgeDoubletCoord A (d3Next i) := by
  funext i
  fin_cases i <;>
    simp [d3AlternatingEdgeDoubletCoord, d3SignScalarCoord,
      d3AlternatingEdgeRaw, d3Conjugate, d3Next, d3Next2] <;> ring

/-- Reflection acts on the alternating-edge doublet by the sign-twisted
standard action. -/
theorem d3AlternatingEdgeDoublet_reflection (A : FamilyMatrix) :
    d3AlternatingEdgeDoubletCoord (d3Conjugate d3Swap A) =
      fun i => -d3AlternatingEdgeDoubletCoord A (d3Swap i) := by
  funext i
  fin_cases i <;>
    simp [d3AlternatingEdgeDoubletCoord, d3SignScalarCoord,
      d3AlternatingEdgeRaw, d3Conjugate, d3Swap, d3Next, d3Next2]
  <;> ring

/-- The sign coordinate is fixed by the cycle. -/
theorem d3SignScalar_rotation (A : FamilyMatrix) :
    d3SignScalarCoord (d3Conjugate d3Next A) = d3SignScalarCoord A := by
  simp [d3SignScalarCoord, d3AlternatingEdgeRaw,
    d3Conjugate, d3Next, d3Next2]
  ring

/-- The sign coordinate changes sign under reflection. -/
theorem d3SignScalar_reflection (A : FamilyMatrix) :
    d3SignScalarCoord (d3Conjugate d3Swap A) =
      -d3SignScalarCoord A := by
  simp [d3SignScalarCoord, d3AlternatingEdgeRaw,
    d3Conjugate, d3Swap, d3Next, d3Next2]
  ring

/-! ### Explicit native up/down mass-remainder coordinates -/

noncomputable def cpUpD3DiagonalCoordinates : FamilyIndex → ℂ := fun i =>
  if i = 2 then (1 : ℂ) / 6 else -(1 : ℂ) / 12

noncomputable def cpUpD3SymmetricEdgeCoordinates : FamilyIndex → ℂ := fun i =>
  if i = 2 then 3 else -(3 : ℂ) / 2

def cpUpD3AlternatingEdgeCoordinates : FamilyIndex → ℂ := fun _ => 0

noncomputable def cpDownD3DiagonalCoordinates (k : ℝ) : FamilyIndex → ℂ := fun i =>
  if i = 0 then -((8 : ℂ) * (k : ℂ)^2 + 1) / 12
  else if i = 1 then (4 * (k : ℂ)^2 + 12 * (k : ℂ) - 1) / 12
  else (2 * (k : ℂ)^2 - 6 * (k : ℂ) + 1) / 6

noncomputable def cpDownD3SymmetricEdgeCoordinates (k : ℝ) : FamilyIndex → ℂ := fun i =>
  if i = 2 then (2 * (k : ℂ) + 1) / 3
  else -(2 * (k : ℂ) + 1) / 6

noncomputable def cpDownD3AlternatingEdgeCoordinates (k : ℝ) : FamilyIndex → ℂ := fun i =>
  if i = 0 then -16 * Complex.I * (k : ℂ) / 3
  else 8 * Complex.I * (k : ℂ) / 3

noncomputable def cpDownD3SignCoordinate (k : ℝ) : ℂ :=
  -4 * Complex.I * (k : ℂ) / 3

/-- Exact diagonal-doublet coordinates of the native up-sector mass
remainder. -/
theorem cpUpD3DiagonalCoordinates_eq :
    (d3BreakingCoordinatesOf cpUpMassSquared).diagonal.val =
      cpUpD3DiagonalCoordinates := by
  funext i
  fin_cases i <;>
    simp [d3BreakingCoordinatesOf, cpUpD3DiagonalCoordinates,
      d3DiagonalDoubletCoord, d3AverageDiagonal, cpUpMassSquared,
      Matrix.of_apply] <;>
    norm_num

/-- Exact symmetric-edge doublet coordinates of the native up-sector mass
remainder. -/
theorem cpUpD3SymmetricEdgeCoordinates_eq :
    (d3BreakingCoordinatesOf cpUpMassSquared).symmetricEdge.val =
      cpUpD3SymmetricEdgeCoordinates := by
  funext i
  fin_cases i <;>
    simp [d3BreakingCoordinatesOf, cpUpD3SymmetricEdgeCoordinates,
      d3SymmetricEdgeDoubletCoord, d3SymmetricEdgeMean,
      d3SymmetricEdgeRaw, cpUpMassSquared, d3Next, d3Next2,
      Matrix.of_apply] <;>
    norm_num

/-- The up-sector alternating-edge and sign coordinates vanish. -/
theorem cpUpD3AlternatingCoordinates_eq :
    (d3BreakingCoordinatesOf cpUpMassSquared).alternatingEdge.val =
      cpUpD3AlternatingEdgeCoordinates ∧
    (d3BreakingCoordinatesOf cpUpMassSquared).sign = 0 := by
  constructor
  · funext i
    fin_cases i <;>
      simp [d3BreakingCoordinatesOf, cpUpD3AlternatingEdgeCoordinates,
        d3AlternatingEdgeDoubletCoord, d3SignScalarCoord,
        d3AlternatingEdgeRaw, cpUpMassSquared, d3Next, d3Next2,
        Matrix.of_apply] <;>
      norm_num
  · simp [d3BreakingCoordinatesOf, d3SignScalarCoord,
      d3AlternatingEdgeRaw, cpUpMassSquared, d3Next, d3Next2,
      Matrix.of_apply]

/-- Exact diagonal-doublet coordinates of the native down-sector mass
remainder. -/
theorem cpDownD3DiagonalCoordinates_eq (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).diagonal.val =
      cpDownD3DiagonalCoordinates k := by
  funext i
  fin_cases i <;>
    simp [d3BreakingCoordinatesOf, cpDownD3DiagonalCoordinates,
      d3DiagonalDoubletCoord, d3AverageDiagonal, cpDownMassSquared,
      d3Next, d3Next2, Matrix.of_apply] <;>
    push_cast <;> norm_num <;> ring

/-- Exact symmetric-edge doublet coordinates of the native down-sector mass
remainder. -/
theorem cpDownD3SymmetricEdgeCoordinates_eq (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).symmetricEdge.val =
      cpDownD3SymmetricEdgeCoordinates k := by
  funext i
  fin_cases i <;>
    simp [d3BreakingCoordinatesOf, cpDownD3SymmetricEdgeCoordinates,
      d3SymmetricEdgeDoubletCoord, d3SymmetricEdgeMean,
      d3SymmetricEdgeRaw, cpDownMassSquared, d3Next, d3Next2] <;>
    push_cast <;> ring

/-- Exact alternating-edge doublet coordinates of the native down-sector
mass remainder. -/
theorem cpDownD3AlternatingCoordinates_eq (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).alternatingEdge.val =
      cpDownD3AlternatingEdgeCoordinates k := by
  funext i
  fin_cases i <;>
    simp [d3BreakingCoordinatesOf, cpDownD3AlternatingEdgeCoordinates,
      d3AlternatingEdgeDoubletCoord, d3SignScalarCoord,
      d3AlternatingEdgeRaw, cpDownMassSquared, d3Next, d3Next2] <;>
    push_cast <;> ring

/-- The scalar sign coordinate of the down-sector D₃-breaking remainder is
`-4 i k / 3`. -/
theorem cpDownD3SignCoordinate_eq (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign =
      cpDownD3SignCoordinate k := by
  simp [d3BreakingCoordinatesOf, cpDownD3SignCoordinate,
    d3SignScalarCoord, d3AlternatingEdgeRaw,
    cpDownMassSquared, d3Next, d3Next2, Matrix.of_apply] <;>
    push_cast <;> norm_num <;> ring

/-- The native down-sector sign coordinate vanishes exactly when its native
`120` coefficient vanishes. -/
theorem cpDownD3SignCoordinate_eq_zero_iff (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign = 0 ↔ k = 0 := by
  rw [cpDownD3SignCoordinate_eq]
  constructor
  · intro h
    simp only [cpDownD3SignCoordinate] at h
    have h' : (4 : ℂ) * (Complex.I * (k : ℂ)) = 0 := by
      linear_combination (-3 : ℤ) * h
    have hIk : Complex.I * (k : ℂ) = 0 := by
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)
    have hk : (k : ℂ) = 0 :=
      (mul_eq_zero.mp hIk).resolve_left Complex.I_ne_zero
    exact_mod_cast hk
  · rintro rfl
    norm_num [cpDownD3SignCoordinate]

/-- The down-sector sign coordinate vanishes exactly when the native
alternating `120` Yukawa channel vanishes. -/
theorem cpDownD3SignCoordinate_eq_zero_iff_native120 (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign = 0 ↔
      cpDown120Channel k = 0 := by
  rw [cpDownD3SignCoordinate_eq_zero_iff,
    cpDown120Channel_eq_zero_iff]

/-- All seven irreducible coordinates of the up-sector D₃-breaking
remainder, with the two standard edge copies and sign component displayed. -/
theorem cpUpD3BreakingCoordinates_eq :
    (d3BreakingCoordinatesOf cpUpMassSquared).diagonal.val =
      cpUpD3DiagonalCoordinates ∧
    (d3BreakingCoordinatesOf cpUpMassSquared).symmetricEdge.val =
      cpUpD3SymmetricEdgeCoordinates ∧
    (d3BreakingCoordinatesOf cpUpMassSquared).alternatingEdge.val =
      cpUpD3AlternatingEdgeCoordinates ∧
    (d3BreakingCoordinatesOf cpUpMassSquared).sign = 0 := by
  exact ⟨cpUpD3DiagonalCoordinates_eq,
    ⟨cpUpD3SymmetricEdgeCoordinates_eq,
      ⟨cpUpD3AlternatingCoordinates_eq.1,
        cpUpD3AlternatingCoordinates_eq.2⟩⟩⟩

/-- All seven irreducible coordinates of the parameterized native
 down-sector D₃-breaking remainder. -/
theorem cpDownD3BreakingCoordinates_eq (k : ℝ) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).diagonal.val =
      cpDownD3DiagonalCoordinates k ∧
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).symmetricEdge.val =
      cpDownD3SymmetricEdgeCoordinates k ∧
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).alternatingEdge.val =
      cpDownD3AlternatingEdgeCoordinates k ∧
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign =
      cpDownD3SignCoordinate k := by
  exact ⟨cpDownD3DiagonalCoordinates_eq k,
    ⟨cpDownD3SymmetricEdgeCoordinates_eq k,
      ⟨cpDownD3AlternatingCoordinates_eq k,
        cpDownD3SignCoordinate_eq k⟩⟩⟩

/-! ### The native CP invariant in irreducible mass-remainder coordinates -/

/-- The CP-odd cubic trace written as a polynomial in the down-sector sign
coordinate `q`.  On this native one-parameter slice, all other irreducible
coordinates are fixed polynomial functions of the same native coefficient. -/
theorem nativeCPTrace_eq_downD3SignCoordinate (k : ℝ) :
    nativeCPTrace k =
      (2511 : ℂ) / 64 *
        ((d3BreakingCoordinatesOf (cpDownMassSquared k)).sign)^3 *
        ((9 : ℂ) / 8 *
          (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign^2 +
          (3 * Complex.I / 4) *
            (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign + 35) := by
  rw [cpDownD3SignCoordinate_eq, nativeCPTrace_eq]
  simp only [cpDownD3SignCoordinate]
  push_cast
  ring_nf
  rw [show (Complex.I : ℂ)^5 = Complex.I from by
      simp [pow_succ, Complex.I_sq],
    show (Complex.I : ℂ)^3 = -Complex.I from by
      simp [pow_succ, Complex.I_sq]]
  ring

/-- The native CP trace is nonzero exactly when the down sign coordinate and
the residual quadratic factor are both nonzero. -/
theorem nativeCPTrace_ne_zero_iff_downD3Coordinates (k : ℝ) :
    nativeCPTrace k ≠ 0 ↔
      (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign ≠ 0 ∧
      ((9 : ℂ) / 8 *
        (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign^2 +
        (3 * Complex.I / 4) *
          (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign + 35) ≠ 0 := by
  rw [nativeCPTrace_eq_downD3SignCoordinate]
  constructor
  · intro h
    constructor
    · intro hq
      apply h
      rw [hq]
      simp
    · intro hp
      apply h
      rw [hp]
      simp
  · rintro ⟨hq, hp⟩
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact pow_ne_zero 3 hq
    · exact hp

/-- The concrete native CP witness has down sign coordinate `4 i / 3`. -/
theorem cpDownD3SignCoordinate_at_minus_one :
    (d3BreakingCoordinatesOf (cpDownMassSquared (-1))).sign =
      (4 : ℂ) * Complex.I / 3 := by
  rw [cpDownD3SignCoordinate_eq]
  norm_num [cpDownD3SignCoordinate]

/-- The exact CP invariant at the witness, expressed only through its
irreducible down-sector sign coordinate. -/
theorem nativeCPTrace_at_minus_one_from_downD3Coordinates :
    nativeCPTrace (-1) = -2976 * Complex.I := by
  rw [nativeCPTrace_eq_downD3SignCoordinate,
    cpDownD3SignCoordinate_at_minus_one]
  push_cast
  ring_nf
  rw [show (Complex.I : ℂ)^5 = Complex.I from by
      simp [pow_succ, Complex.I_sq],
    show (Complex.I : ℂ)^3 = -Complex.I from by
      simp [pow_succ, Complex.I_sq]]
  ring

/-- For the selected native slice, a nonzero down sign coordinate is
necessary for a nonzero cubic CP trace. -/
theorem nativeCPTrace_ne_zero_implies_downD3SignCoordinate_ne_zero
    (k : ℝ) (h : nativeCPTrace k ≠ 0) :
    (d3BreakingCoordinatesOf (cpDownMassSquared k)).sign ≠ 0 := by
  have hcoords := (nativeCPTrace_ne_zero_iff_downD3Coordinates k).mp h
  exact hcoords.1

end D3BreakingCoordinates
end Physics
end Uroboraeus

#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DoubletJ_commutes_with_cycle
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DoubletJ_anticommutes_with_reflection
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DoubletJ_squared
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DiagonalDoubletCoord_sum
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SymmetricEdgeDoubletCoord_sum
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3AlternatingEdgeDoubletCoord_sum
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SymmetricEdgeMean_eq_two_invariantOffDiagonal
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SignAverage_eq_signMatrix
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3BreakingCoordinates_reconstruct
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3BreakingCoordinates_decomposition
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3CompleteCoordinates_ext
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DiagonalDoublet_rotation
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3DiagonalDoublet_reflection
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SymmetricEdgeDoublet_rotation
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SymmetricEdgeDoublet_reflection
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3AlternatingEdgeDoublet_rotation
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3AlternatingEdgeDoublet_reflection
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SignScalar_rotation
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.d3SignScalar_reflection
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpUpD3DiagonalCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpUpD3SymmetricEdgeCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpUpD3AlternatingCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3DiagonalCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3SymmetricEdgeCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3AlternatingCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3SignCoordinate_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3SignCoordinate_eq_zero_iff
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3SignCoordinate_eq_zero_iff_native120
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpUpD3BreakingCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3BreakingCoordinates_eq
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.nativeCPTrace_eq_downD3SignCoordinate
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.nativeCPTrace_ne_zero_iff_downD3Coordinates
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.cpDownD3SignCoordinate_at_minus_one
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.nativeCPTrace_at_minus_one_from_downD3Coordinates
#print axioms Uroboraeus.Physics.D3BreakingCoordinates.nativeCPTrace_ne_zero_implies_downD3SignCoordinate_ne_zero
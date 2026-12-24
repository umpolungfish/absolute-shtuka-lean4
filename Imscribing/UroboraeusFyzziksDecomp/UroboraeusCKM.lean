import Imscribing.UroboraeusFyzziksDecomp.UroboraeusJarlskog

/-!
# Uroboraeus: explicit three-family CKM parameterization

This module connects the basis-independent Jarlskog trace identity in
`UroboraeusJarlskog` to the standard three-angle/one-phase CKM matrix.

The phase is represented by a unit complex number `phase`; `sinDelta` records
its imaginary part through `phase - star phase = 2 i sinDelta`.  Thus the
parameterization is algebraic and does not depend on a particular theorem
about `Complex.exp` or trigonometric normalization.  Taking
`phase = exp (i * δ)` gives `sinDelta = sin δ`.

The module proves both row and column orthonormality, i.e. the two
entrywise identities `V * Vᴴ = 1` and `Vᴴ * V = 1`.  The CKM quartet identity
then gives the usual Jarlskog parameterization.
-/

namespace Uroboraeus.Physics.CKM

abbrev Family := Fin 3

/-- Parameters for the standard three-angle CKM parameterization.

The six real parameters are the cosines and sines of the three mixing angles.
The complex number `phase` is the unit phase `e^(iδ)`, and `sinDelta` is its
imaginary part.  The four normalization identities are recorded explicitly,
so the algebraic theorems do not depend on a particular trigonometric API.
-/
structure Parameters where
  c12 : ℝ
  s12 : ℝ
  c23 : ℝ
  s23 : ℝ
  c13 : ℝ
  s13 : ℝ
  phase : ℂ
  sinDelta : ℝ
  norm12 : c12 ^ 2 + s12 ^ 2 = 1
  norm23 : c23 ^ 2 + s23 ^ 2 = 1
  norm13 : c13 ^ 2 + s13 ^ 2 = 1
  phaseUnit : star phase * phase = 1
  phaseImag : phase - star phase = (2 : ℂ) * Complex.I * (sinDelta : ℂ)

/-- The reverse-order unit-modulus identity for the phase. -/
theorem phaseUnitRight (p : Parameters) :
    p.phase * star p.phase = 1 := by
  calc
    p.phase * star p.phase = star p.phase * p.phase := mul_comm _ _
    _ = 1 := p.phaseUnit

theorem phase_ne_zero (p : Parameters) : p.phase ≠ 0 := by
  intro h
  have h1 := phaseUnitRight p
  rw [h, zero_mul] at h1
  simp at h1

/-- The conjugate of the phase is its inverse, so paired products cancel. -/
theorem starPhase_eq_inv (p : Parameters) :
    (starRingEnd ℂ) p.phase = (p.phase)⁻¹ := by
  have h : (starRingEnd ℂ) p.phase = star p.phase := rfl
  rw [h]
  exact eq_inv_of_mul_eq_one_left (p.phaseUnit)

/-- Pair the phase with its conjugate around an arbitrary factor. -/
theorem phaseStarMul (p : Parameters) (r : ℂ) :
    p.phase * r * star p.phase = r := by
  rw [mul_assoc, mul_comm r (star p.phase), ← mul_assoc, phaseUnitRight p,
    one_mul]

/-- Pair the conjugate with the phase around an arbitrary factor. -/
theorem starPhaseMul (p : Parameters) (r : ℂ) :
    star p.phase * r * p.phase = r := by
  rw [mul_assoc, mul_comm r p.phase, ← mul_assoc, p.phaseUnit, one_mul]

/-- The standard PDG three-family CKM matrix, with family indices `0,1,2`.

The convention is

`V = [[ c12 c13, s12 c13, s13 phase* ],
      [-s12 c23-c12 s23 s13 phase, c12 c23-s12 s23 s13 phase, s23 c13],
      [ s12 s23-c12 c23 s13 phase,-c12 s23-s12 c23 s13 phase, c23 c13]]`.
-/
def matrix (p : Parameters) (i j : Family) : ℂ :=
  if i = 0 then
    if j = 0 then (p.c12 * p.c13 : ℝ)
    else if j = 1 then (p.s12 * p.c13 : ℝ)
    else (p.s13 : ℂ) * star p.phase
  else if i = 1 then
    if j = 0 then -((p.s12 * p.c23 : ℝ) : ℂ) -
        ((p.c12 * p.s23 * p.s13 : ℝ) : ℂ) * p.phase
    else if j = 1 then ((p.c12 * p.c23 : ℝ) : ℂ) -
        ((p.s12 * p.s23 * p.s13 : ℝ) : ℂ) * p.phase
    else (p.s23 * p.c13 : ℝ)
  else
    if j = 0 then ((p.s12 * p.s23 : ℝ) : ℂ) -
        ((p.c12 * p.c23 * p.s13 : ℝ) : ℂ) * p.phase
    else if j = 1 then -((p.c12 * p.s23 : ℝ) : ℂ) -
        ((p.s12 * p.c23 * p.s13 : ℝ) : ℂ) * p.phase
    else (p.c23 * p.c13 : ℝ)

/-- Entry `(i,j)` of `V Vᴴ`, written as a three-term row inner product. -/
def rowPairing (V : Family → Family → ℂ) (i j : Family) : ℂ :=
  V i 0 * star (V j 0) +
    V i 1 * star (V j 1) +
    V i 2 * star (V j 2)

/-- A square matrix is unitary in the row convention precisely when its rows
are orthonormal, equivalently when `V * Vᴴ = 1`. -/
def IsUnitary (V : Family → Family → ℂ) : Prop :=
  ∀ i j, rowPairing V i j = if i = j then 1 else 0

/-- Swapping two rows conjugates their Hermitian inner product. -/
theorem rowPairing_swap (V : Family → Family → ℂ) (i j : Family) :
    rowPairing V j i = star (rowPairing V i j) := by
  simp [rowPairing, star_add, star_mul, mul_comm]

/-! ### Explicit row-pairing expansions -/

theorem matrix_rowPairing_00 (p : Parameters) :
    rowPairing (matrix p) 0 0 =
      (((p.c12 ^ 2 + p.s12 ^ 2) * p.c13 ^ 2 + p.s13 ^ 2 : ℝ) : ℂ) := by
  simp [rowPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul, star_mul,
    mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_rowPairing_01 (p : Parameters) :
    rowPairing (matrix p) 0 1 =
      -((p.c13 * p.s23 * p.s13 : ℝ) : ℂ) * star p.phase *
        (((p.c12 ^ 2 + p.s12 ^ 2) - 1 : ℝ) : ℂ) := by
  simp [rowPairing, matrix, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  ring

theorem matrix_rowPairing_02 (p : Parameters) :
    rowPairing (matrix p) 0 2 =
      -((p.c13 * p.c23 * p.s13 : ℝ) : ℂ) * star p.phase *
        (((p.c12 ^ 2 + p.s12 ^ 2) - 1 : ℝ) : ℂ) := by
  simp [rowPairing, matrix, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  ring

theorem matrix_rowPairing_11 (p : Parameters) :
    rowPairing (matrix p) 1 1 =
      (((p.c12 ^ 2 + p.s12 ^ 2) *
        (p.c23 ^ 2 + p.s23 ^ 2 * p.s13 ^ 2) +
        p.s23 ^ 2 * p.c13 ^ 2 : ℝ) : ℂ) := by
  simp [rowPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul, star_add,
    star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_rowPairing_12 (p : Parameters) :
    rowPairing (matrix p) 1 2 =
      ((p.s23 * p.c23 : ℝ) : ℂ) *
        (((p.s13 ^ 2 * (p.c12 ^ 2 + p.s12 ^ 2) -
          (p.c12 ^ 2 + p.s12 ^ 2) + p.c13 ^ 2 : ℝ) : ℂ)) := by
  simp [rowPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul, star_add,
    star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_rowPairing_22 (p : Parameters) :
    rowPairing (matrix p) 2 2 =
      (((p.c12 ^ 2 + p.s12 ^ 2) *
        (p.s23 ^ 2 + p.c23 ^ 2 * p.s13 ^ 2) +
        p.c23 ^ 2 * p.c13 ^ 2 : ℝ) : ℂ) := by
  simp [rowPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul, star_add,
    star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

/-! ### The CKM matrix is unitary -/

theorem matrix_isUnitary (p : Parameters) : IsUnitary (matrix p) := by
  intro i j
  have h13rev : p.s13 ^ 2 + p.c13 ^ 2 = 1 := by
    nlinarith [p.norm13]
  have h00 :
      (p.c12 ^ 2 + p.s12 ^ 2) * p.c13 ^ 2 + p.s13 ^ 2 = 1 := by
    calc
      (p.c12 ^ 2 + p.s12 ^ 2) * p.c13 ^ 2 + p.s13 ^ 2 =
          p.c13 ^ 2 + p.s13 ^ 2 := by rw [p.norm12]; ring
      _ = 1 := p.norm13
  have h11 :
      (p.c12 ^ 2 + p.s12 ^ 2) *
          (p.c23 ^ 2 + p.s23 ^ 2 * p.s13 ^ 2) +
          p.s23 ^ 2 * p.c13 ^ 2 = 1 := by
    calc
      (p.c12 ^ 2 + p.s12 ^ 2) *
          (p.c23 ^ 2 + p.s23 ^ 2 * p.s13 ^ 2) +
          p.s23 ^ 2 * p.c13 ^ 2 =
          p.c23 ^ 2 + p.s23 ^ 2 * (p.s13 ^ 2 + p.c13 ^ 2) := by
            rw [p.norm12]
            ring
      _ = p.c23 ^ 2 + p.s23 ^ 2 := by rw [h13rev, mul_one]
      _ = 1 := p.norm23
  have h22 :
      (p.c12 ^ 2 + p.s12 ^ 2) *
          (p.s23 ^ 2 + p.c23 ^ 2 * p.s13 ^ 2) +
          p.c23 ^ 2 * p.c13 ^ 2 = 1 := by
    calc
      (p.c12 ^ 2 + p.s12 ^ 2) *
          (p.s23 ^ 2 + p.c23 ^ 2 * p.s13 ^ 2) +
          p.c23 ^ 2 * p.c13 ^ 2 =
          p.s23 ^ 2 + p.c23 ^ 2 * (p.s13 ^ 2 + p.c13 ^ 2) := by
            rw [p.norm12]
            ring
      _ = p.s23 ^ 2 + p.c23 ^ 2 := by rw [h13rev, mul_one]
      _ = 1 := by rw [add_comm]; exact p.norm23
  have h12zero :
      p.s13 ^ 2 * (p.c12 ^ 2 + p.s12 ^ 2) -
        (p.c12 ^ 2 + p.s12 ^ 2) + p.c13 ^ 2 = 0 := by
    rw [p.norm12]
    nlinarith [p.norm13]
  fin_cases i <;> fin_cases j <;> beta_reduce
  · show rowPairing (matrix p) (0 : Family) (0 : Family) =
      if (0 : Family) = (0 : Family) then 1 else 0
    rw [matrix_rowPairing_00]
    simpa using (congrArg (fun x : ℝ => (x : ℂ)) h00)
  · show rowPairing (matrix p) (0 : Family) (1 : Family) =
      if (0 : Family) = (1 : Family) then 1 else 0
    rw [matrix_rowPairing_01, p.norm12]
    simp
  · show rowPairing (matrix p) (0 : Family) (2 : Family) =
      if (0 : Family) = (2 : Family) then 1 else 0
    rw [matrix_rowPairing_02, p.norm12]
    simp
  · show rowPairing (matrix p) (1 : Family) (0 : Family) =
      if (1 : Family) = (0 : Family) then 1 else 0
    rw [rowPairing_swap, matrix_rowPairing_01]
    simp [p.norm12]
  · show rowPairing (matrix p) (1 : Family) (1 : Family) =
      if (1 : Family) = (1 : Family) then 1 else 0
    rw [matrix_rowPairing_11]
    simpa using (congrArg (fun x : ℝ => (x : ℂ)) h11)
  · show rowPairing (matrix p) (1 : Family) (2 : Family) =
      if (1 : Family) = (2 : Family) then 1 else 0
    rw [matrix_rowPairing_12, h12zero]
    simp
  · show rowPairing (matrix p) (2 : Family) (0 : Family) =
      if (2 : Family) = (0 : Family) then 1 else 0
    rw [rowPairing_swap, matrix_rowPairing_02]
    simp [p.norm12]
  · show rowPairing (matrix p) (2 : Family) (1 : Family) =
      if (2 : Family) = (1 : Family) then 1 else 0
    rw [rowPairing_swap, matrix_rowPairing_12, h12zero]
    simp
  · show rowPairing (matrix p) (2 : Family) (2 : Family) =
      if (2 : Family) = (2 : Family) then 1 else 0
    rw [matrix_rowPairing_22]
    simpa using (congrArg (fun x : ℝ => (x : ℂ)) h22)

/-! ### Explicit column-pairing expansions and right unitarity -/

/-- Entry `(i,j)` of `Vᴴ V`, written as a three-term column inner product. -/
def columnPairing (V : Family → Family → ℂ) (i j : Family) : ℂ :=
  star (V 0 i) * V 0 j +
    star (V 1 i) * V 1 j +
    star (V 2 i) * V 2 j

/-- The columns of a square family matrix are orthonormal. -/
def HasOrthonormalColumns (V : Family → Family → ℂ) : Prop :=
  ∀ i j, columnPairing V i j = if i = j then 1 else 0

/-- Swapping two columns conjugates their Hermitian inner product. -/
theorem columnPairing_swap (V : Family → Family → ℂ) (i j : Family) :
    columnPairing V j i = star (columnPairing V i j) := by
  simp [columnPairing, star_add, star_mul, mul_comm]

theorem matrix_columnPairing_00 (p : Parameters) :
    columnPairing (matrix p) 0 0 =
      (((p.c12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2 *
        (p.c23 ^ 2 + p.s23 ^ 2)) +
        p.s12 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul,
    star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_columnPairing_01 (p : Parameters) :
    columnPairing (matrix p) 0 1 =
      ((p.c12 * p.s12 : ℝ) : ℂ) *
        (((p.c13 ^ 2 + p.s13 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) -
          (p.c23 ^ 2 + p.s23 ^ 2) : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul,
    star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_columnPairing_02 (p : Parameters) :
    columnPairing (matrix p) 0 2 =
      -((p.c12 * p.c13 * p.s13 : ℝ) : ℂ) * star p.phase *
        (((p.c23 ^ 2 + p.s23 ^ 2 - 1 : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, star_add, star_mul,
    mul_comm, mul_left_comm, mul_assoc]
  push_cast
  ring

theorem matrix_columnPairing_11 (p : Parameters) :
    columnPairing (matrix p) 1 1 =
      (((p.s12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2 *
        (p.c23 ^ 2 + p.s23 ^ 2)) +
        p.c12 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul,
    star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

theorem matrix_columnPairing_12 (p : Parameters) :
    columnPairing (matrix p) 1 2 =
      -((p.s12 * p.c13 * p.s13 : ℝ) : ℂ) * star p.phase *
        (((p.c23 ^ 2 + p.s23 ^ 2 - 1 : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, star_add, star_mul,
    mul_comm, mul_left_comm, mul_assoc]
  push_cast
  ring

theorem matrix_columnPairing_22 (p : Parameters) :
    columnPairing (matrix p) 2 2 =
      (((p.s13 ^ 2 + p.c13 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) : ℝ) : ℂ)) := by
  simp [columnPairing, matrix, p.phaseUnit, phaseUnitRight, phaseStarMul, starPhaseMul,
    star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]
  push_cast
  have hne := phase_ne_zero p
  rw [starPhase_eq_inv] <;>
    (field_simp; try ring)

/-- The explicitly parameterized CKM matrix has orthonormal columns:
`Vᴴ V = I`.  This is proved independently by all six column pairings. -/
theorem matrix_hasOrthonormalColumns (p : Parameters) :
    HasOrthonormalColumns (matrix p) := by
  have h23 : p.c23 ^ 2 + p.s23 ^ 2 = 1 := p.norm23
  have h00 : p.c12 ^ 2 *
      (p.c13 ^ 2 + p.s13 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2)) +
      p.s12 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) = 1 := by
    rw [h23]
    calc
      p.c12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2 * 1) + p.s12 ^ 2 * 1 =
          p.c12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2) + p.s12 ^ 2 := by ring
      _ = p.c12 ^ 2 + p.s12 ^ 2 := by rw [p.norm13]; ring
      _ = 1 := p.norm12
  have h11 : p.s12 ^ 2 *
      (p.c13 ^ 2 + p.s13 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2)) +
      p.c12 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) = 1 := by
    rw [h23]
    calc
      p.s12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2 * 1) + p.c12 ^ 2 * 1 =
          p.s12 ^ 2 * (p.c13 ^ 2 + p.s13 ^ 2) + p.c12 ^ 2 := by ring
      _ = p.s12 ^ 2 + p.c12 ^ 2 := by rw [p.norm13]; ring
      _ = 1 := by rw [add_comm]; exact p.norm12
  have h22 : p.s13 ^ 2 +
      p.c13 ^ 2 * (p.c23 ^ 2 + p.s23 ^ 2) = 1 := by
    rw [h23]
    calc
      p.s13 ^ 2 + p.c13 ^ 2 * 1 = p.c13 ^ 2 + p.s13 ^ 2 := by ring
      _ = 1 := p.norm13
  have hoff01 : p.c13 ^ 2 + p.s13 ^ 2 *
      (p.c23 ^ 2 + p.s23 ^ 2) -
      (p.c23 ^ 2 + p.s23 ^ 2) = 0 := by
    rw [h23]
    calc
      p.c13 ^ 2 + p.s13 ^ 2 * 1 - 1 =
          p.c13 ^ 2 + p.s13 ^ 2 - 1 := by ring
      _ = 0 := by rw [p.norm13]; ring
  have hoff02 : p.c23 ^ 2 + p.s23 ^ 2 - 1 = 0 := by
    rw [p.norm23]
    ring
  intro i j
  fin_cases i <;> fin_cases j <;> beta_reduce
  · show columnPairing (matrix p) (0 : Family) (0 : Family) =
      if (0 : Family) = (0 : Family) then 1 else 0
    rw [matrix_columnPairing_00]
    exact congrArg (fun x : ℝ => (x : ℂ)) h00
  · show columnPairing (matrix p) (0 : Family) (1 : Family) =
      if (0 : Family) = (1 : Family) then 1 else 0
    rw [matrix_columnPairing_01, hoff01]
    simp
  · show columnPairing (matrix p) (0 : Family) (2 : Family) =
      if (0 : Family) = (2 : Family) then 1 else 0
    rw [matrix_columnPairing_02, hoff02]
    simp
  · show columnPairing (matrix p) (1 : Family) (0 : Family) =
      if (1 : Family) = (0 : Family) then 1 else 0
    rw [columnPairing_swap, matrix_columnPairing_01, hoff01]
    simp
  · show columnPairing (matrix p) (1 : Family) (1 : Family) =
      if (1 : Family) = (1 : Family) then 1 else 0
    rw [matrix_columnPairing_11]
    exact congrArg (fun x : ℝ => (x : ℂ)) h11
  · show columnPairing (matrix p) (1 : Family) (2 : Family) =
      if (1 : Family) = (2 : Family) then 1 else 0
    rw [matrix_columnPairing_12, hoff02]
    simp
  · show columnPairing (matrix p) (2 : Family) (0 : Family) =
      if (2 : Family) = (0 : Family) then 1 else 0
    rw [columnPairing_swap, matrix_columnPairing_02, hoff02]
    simp
  · show columnPairing (matrix p) (2 : Family) (1 : Family) =
      if (2 : Family) = (1 : Family) then 1 else 0
    rw [columnPairing_swap, matrix_columnPairing_12, hoff02]
    simp
  · show columnPairing (matrix p) (2 : Family) (2 : Family) =
      if (2 : Family) = (2 : Family) then 1 else 0
    rw [matrix_columnPairing_22]
    exact congrArg (fun x : ℝ => (x : ℂ)) h22

/-- The CKM parameterization satisfies both row and column unitarity. -/
theorem matrix_biunitary (p : Parameters) :
    IsUnitary (matrix p) ∧ HasOrthonormalColumns (matrix p) :=
  ⟨matrix_isUnitary p, matrix_hasOrthonormalColumns p⟩

/-! ### The CKM quartet and the standard Jarlskog parameter -/

/-- The rephasing-invariant CKM quartet `Vud Vcs conj(Vus) conj(Vcd)`. -/
def quartetOfMatrix (V : Family → Family → ℂ) : ℂ :=
  V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)

def quartet (p : Parameters) : ℂ := quartetOfMatrix (matrix p)

/-- Row and column phase changes of a mixing matrix. -/
def rephaseMatrix (V : Family → Family → ℂ)
    (left right : Family → ℂ) (i j : Family) : ℂ :=
  left i * V i j * right j

/-- A family of phases is unitary when every entry has unit modulus. -/
def UnitPhases (u : Family → ℂ) : Prop :=
  ∀ i, star (u i) * u i = 1

/-- The CKM quartet is invariant under arbitrary unitary rephasings of rows
and columns. -/
theorem quartet_rephasing_invariant
    (V : Family → Family → ℂ) (left right : Family → ℂ)
    (hleft : UnitPhases left) (hright : UnitPhases right) :
    quartetOfMatrix (rephaseMatrix V left right) = quartetOfMatrix V := by
  have hleft' : ∀ i, left i * star (left i) = 1 := by
    intro i
    rw [mul_comm]
    exact hleft i
  have hright' : ∀ i, right i * star (right i) = 1 := by
    intro i
    rw [mul_comm]
    exact hright i
  simp only [quartetOfMatrix, rephaseMatrix, star_mul]
  linear_combination
    (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0)) * hleft' 0 +
      (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) *
        (left 0 * star (left 0))) * hright' 0 +
      (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) *
        (left 0 * star (left 0)) * (right 0 * star (right 0))) *
        hleft' 1 +
      (V 0 0 * V 1 1 * star (V 0 1) * star (V 1 0) *
        (left 0 * star (left 0)) * (right 0 * star (right 0)) *
        (left 1 * star (left 1))) * hright' 1

/-- The imaginary part of the CKM quartet, represented algebraically as
`(Q - conj Q)/(2i)`. -/
noncomputable def jarlskogCKM (p : Parameters) : ℂ :=
  (quartet p - star (quartet p)) / ((2 : ℂ) * Complex.I)

/-- The parameterized CP invariant does not change under independent unitary
rephasings of the three up- and three down-family basis vectors. -/
theorem jarlskogCKM_rephasing_invariant
    (p : Parameters) (left right : Family → ℂ)
    (hleft : UnitPhases left) (hright : UnitPhases right) :
    (quartetOfMatrix (rephaseMatrix (matrix p) left right) -
      star (quartetOfMatrix (rephaseMatrix (matrix p) left right))) /
        ((2 : ℂ) * Complex.I) = jarlskogCKM p := by
  rw [quartet_rephasing_invariant (matrix p) left right hleft hright]
  rfl

theorem quartet_skew_formula (p : Parameters) :
    quartet p - star (quartet p) =
      (((p.c12 * p.s12 * p.c13 ^ 2 * p.s23 * p.c23 * p.s13 *
        (p.c12 ^ 2 + p.s12 ^ 2) : ℝ) : ℂ)) *
        (p.phase - star p.phase) := by
  simp [quartet, quartetOfMatrix, matrix, star_mul, star_add, mul_comm,
    mul_left_comm, mul_assoc]
  push_cast
  ring

/-- The CKM quartet gives the usual three-angle/one-phase Jarlskog formula:
`J = c12 s12 c23 s23 c13² s13 sin(δ)`.

Here `sinDelta` is fixed by the phase relation in `Parameters`.
-/
theorem jarlskogCKM_parameterization (p : Parameters) :
    jarlskogCKM p =
      ((p.c12 * p.s12 * p.c23 * p.s23 * p.c13 ^ 2 *
        p.s13 * p.sinDelta : ℝ) : ℂ) := by
  unfold jarlskogCKM
  rw [quartet_skew_formula, p.norm12, p.phaseImag]
  field_simp [Complex.I_ne_zero]
  push_cast
  ring

/-- The parameterized CKM Jarlskog invariant is real. -/
theorem jarlskogCKM_isReal (p : Parameters) :
    star (jarlskogCKM p) = jarlskogCKM p := by
  rw [jarlskogCKM_parameterization]
  simp

/-- CP-odd mixing vanishes whenever the phase sine or one of the mixing
sine/cosine factors vanishes. -/
theorem jarlskogCKM_zero_of_vanishing_factor (p : Parameters)
    (h : p.c12 * p.s12 * p.c23 * p.s23 * p.c13 ^ 2 *
      p.s13 * p.sinDelta = 0) :
    jarlskogCKM p = 0 := by
  rw [jarlskogCKM_parameterization, h]
  simp

/-- The CKM CP-odd invariant is nonzero exactly when the complete product of
mixing-angle and phase factors is nonzero. -/
theorem jarlskogCKM_ne_zero_iff (p : Parameters) :
    jarlskogCKM p ≠ 0 ↔
      p.c12 * p.s12 * p.c23 * p.s23 * p.c13 ^ 2 *
        p.s13 * p.sinDelta ≠ 0 := by
  rw [jarlskogCKM_parameterization]
  constructor
  · intro h hzero
    apply h
    simp [hzero]
  · intro h hzero
    apply h
    exact_mod_cast hzero

#print axioms phaseUnitRight
#print axioms phase_ne_zero
#print axioms starPhase_eq_inv
#print axioms phaseStarMul
#print axioms starPhaseMul
#print axioms rowPairing_swap
#print axioms matrix_rowPairing_00
#print axioms matrix_rowPairing_01
#print axioms matrix_rowPairing_02
#print axioms matrix_rowPairing_11
#print axioms matrix_rowPairing_12
#print axioms matrix_rowPairing_22
#print axioms matrix_isUnitary
#print axioms columnPairing_swap
#print axioms matrix_columnPairing_00
#print axioms matrix_columnPairing_01
#print axioms matrix_columnPairing_02
#print axioms matrix_columnPairing_11
#print axioms matrix_columnPairing_12
#print axioms matrix_columnPairing_22
#print axioms matrix_hasOrthonormalColumns
#print axioms matrix_biunitary
#print axioms quartet_rephasing_invariant
#print axioms jarlskogCKM_rephasing_invariant
#print axioms quartet_skew_formula
#print axioms jarlskogCKM_parameterization
#print axioms jarlskogCKM_isReal
#print axioms jarlskogCKM_zero_of_vanishing_factor
#print axioms jarlskogCKM_ne_zero_iff

end Uroboraeus.Physics.CKM

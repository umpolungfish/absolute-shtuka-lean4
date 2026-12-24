import Imscribing.UroboraeusFyzziksDecomp.UroboraeusFlavor

/-!
# Uroboraeus: three-family Jarlskog identities and D₃ decomposition

This module adds two coordinate-level flavor results.

1. For a Hermitian down-sector operator in an up-sector mass eigenbasis,
   the trace of the cube of the mass commutator is expressed by the oriented
   three-cycle product.  With the down-sector Vandermonde nonzero, this gives
   an exact Jarlskog-style factorization.
2. The three-family permutation representation splits explicitly into its
   constant singlet and the two-dimensional sum-zero plane.  The cyclic and
   reflection actions preserve both pieces, and the difference plane has an
   explicit two-vector spanning formula.

The Jarlskog scalar below is defined from the Hermitian cycle product and the
chosen down-sector mass ordering.  No parameterization of a CKM matrix is
assumed; that identification is a separate construction.
-/

namespace Uroboraeus.Physics.Flavor

/-- A sum over the three family labels, written explicitly for computation. -/
def sumFamily (f : Family → ℂ) : ℂ := f 0 + f 1 + f 2

/-- The oriented cycle product of a three-by-three family operator. -/
def familyCycleProduct (B : Family → Family → ℂ) : ℂ :=
  B 0 1 * B 1 2 * B 2 0

/-- The reverse-oriented product, written using entrywise conjugates. -/
def familyCycleReverse (B : Family → Family → ℂ) : ℂ :=
  star (B 0 1) * star (B 1 2) * star (B 2 0)

/-- Hermitian symmetry for a matrix given by its coordinate entries. -/
def HermitianEntries (B : Family → Family → ℂ) : Prop :=
  ∀ i j, B j i = star (B i j)

/-- The up-sector mass Vandermonde in the fixed family ordering `0,1,2`. -/
def massVandermonde (m : Family → ℝ) : ℝ :=
  (m 0 - m 1) * (m 1 - m 2) * (m 2 - m 0)

/-- The `(i,j)` entry of the commutator of a diagonal mass matrix with `B`. -/
def massCommutatorEntry (m : Family → ℝ)
    (B : Family → Family → ℂ) (i j : Family) : ℂ :=
  ((m i : ℂ) - (m j : ℂ)) * B i j

/-- Coordinate expansion of `Tr([Dₘ,B]^3)`.

    For matrix entries `Cᵢⱼ`, this is the standard finite expansion
    `Σᵢⱼₖ Cᵢⱼ Cⱼₖ Cₖᵢ` of the trace of the cube. -/
def massCommutatorCubeTrace (m : Family → ℝ)
    (B : Family → Family → ℂ) : ℂ :=
  sumFamily (fun i =>
    sumFamily (fun j =>
      sumFamily (fun k =>
        massCommutatorEntry m B i j *
          massCommutatorEntry m B j k *
          massCommutatorEntry m B k i)))

/-- For a Hermitian three-family operator, only the two orientations of the
    three-cycle contribute to the commutator-cube trace. -/
theorem massCommutatorCubeTrace_cycle_formula
    (m : Family → ℝ) (B : Family → Family → ℂ)
    (hB : HermitianEntries B) :
    massCommutatorCubeTrace m B =
      (3 : ℂ) * (massVandermonde m : ℂ) *
        (familyCycleProduct B - familyCycleReverse B) := by
  have h10 : B 1 0 = star (B 0 1) := hB 0 1
  have h21 : B 2 1 = star (B 1 2) := hB 1 2
  have h02 : B 0 2 = star (B 2 0) := hB 2 0
  simp [massCommutatorCubeTrace, sumFamily, massCommutatorEntry,
    massVandermonde, familyCycleProduct, familyCycleReverse,
    h10, h21, h02] <;> ring

/-- The down-sector Jarlskog scalar associated with a Hermitian operator and
    a fixed ordering of its three eigenvalues.  Its denominator is the
    down-sector mass Vandermonde times `2i`. -/
noncomputable def jarlskogInvariant (B : Family → Family → ℂ)
    (d : Family → ℝ) : ℂ :=
  (familyCycleProduct B - familyCycleReverse B) /
    ((2 : ℂ) * Complex.I * (massVandermonde d : ℂ))

/-- The Jarlskog-style trace factorization in a basis where the up-sector
    mass operator is diagonal.  The down-sector eigenvalues are assumed
    pairwise distinct so the normalized invariant is defined. -/
theorem jarlskog_trace_factorization
    (u d : Family → ℝ) (B : Family → Family → ℂ)
    (hB : HermitianEntries B)
    (hDown : massVandermonde d ≠ 0) :
    massCommutatorCubeTrace u B =
      (6 : ℂ) * Complex.I * jarlskogInvariant B d *
        (massVandermonde u : ℂ) * (massVandermonde d : ℂ) := by
  rw [massCommutatorCubeTrace_cycle_formula u B hB]
  have hDownC : (massVandermonde d : ℂ) ≠ 0 := by
    exact_mod_cast hDown
  have hDen : (2 : ℂ) * Complex.I * (massVandermonde d : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hDownC
  unfold jarlskogInvariant
  field_simp [hDen]
  ring

/-- Degeneracy of any two up-sector masses forces the cubic commutator trace
    to vanish. -/
theorem massCommutatorCubeTrace_zero_of_up_degeneracy
    (u : Family → ℝ) (B : Family → Family → ℂ)
    (hB : HermitianEntries B)
    (h01 : u 0 = u 1 ∨ u 1 = u 2 ∨ u 2 = u 0) :
    massCommutatorCubeTrace u B = 0 := by
  rw [massCommutatorCubeTrace_cycle_formula u B hB]
  rcases h01 with h | h | h
  · simp [massVandermonde, h]
  · simp [massVandermonde, h]
  · simp [massVandermonde, h]

/-- Under Hermitian symmetry, the reverse cycle is the conjugate-oriented
    product of the original three entries. -/
theorem familyCycleReverse_eq_entrywise_conjugates
    (B : Family → Family → ℂ) :
    familyCycleReverse B =
      star (B 0 1) * star (B 1 2) * star (B 2 0) := rfl

/-- The constant mode of a family vector. -/
noncomputable def familySingletPart (v : FamilyState) : FamilyState :=
  fun _ => (v 0 + v 1 + v 2) / 3

/-- The sum-zero component of a family vector. -/
noncomputable def familyDoubletPart (v : FamilyState) : FamilyState :=
  v - familySingletPart v

/-- The coordinate sum of a family vector. -/
def familyCoordinateSum (v : FamilyState) : ℂ := v 0 + v 1 + v 2

/-- Every family vector is the sum of its constant mode and sum-zero mode. -/
theorem family_singlet_doublet_reconstruction (v : FamilyState) :
    v = familySingletPart v + familyDoubletPart v := by
  funext i
  simp [familyDoubletPart]

/-- The doublet projection has coordinate sum zero. -/
theorem family_doubletPart_sum_zero (v : FamilyState) :
    familyCoordinateSum (familyDoubletPart v) = 0 := by
  simp [familyCoordinateSum, familyDoubletPart, familySingletPart]
  field_simp
  ring

/-- The singlet projection is fixed by the cyclic family action. -/
theorem family_singletPart_rotate_invariant (v : FamilyState) :
    familyRotateVec (familySingletPart v) = familySingletPart v := by
  funext i
  simp [familyRotateVec, familyPrev, familyRotate, familySingletPart]

/-- The singlet projection is fixed by the reflection. -/
def familyReflectVec (v : FamilyState) : FamilyState :=
  fun i => v (familyReflect i)

theorem family_singletPart_reflect_invariant (v : FamilyState) :
    familyReflectVec (familySingletPart v) = familySingletPart v := by
  funext i
  simp [familyReflectVec, familyReflect, familySingletPart]

/-- The coordinate sum is invariant under cyclic rotation. -/
theorem familyCoordinateSum_rotate (v : FamilyState) :
    familyCoordinateSum (familyRotateVec v) = familyCoordinateSum v := by
  simp [familyCoordinateSum, familyRotateVec, familyPrev, familyRotate]
  ring

/-- The coordinate sum is invariant under reflection. -/
theorem familyCoordinateSum_reflect (v : FamilyState) :
    familyCoordinateSum (familyReflectVec v) = familyCoordinateSum v := by
  simp [familyCoordinateSum, familyReflectVec, familyReflect]
  ring

/-- The sum-zero doublet is preserved by cyclic rotation. -/
theorem family_doubletPart_rotate_equivariant (v : FamilyState) :
    familyRotateVec (familyDoubletPart v) =
      familyDoubletPart (familyRotateVec v) := by
  funext i
  simp [familyDoubletPart, familySingletPart, familyRotateVec,
    familyPrev, familyRotate]
  field_simp
  ring

/-- The sum-zero doublet is preserved by reflection. -/
theorem family_doubletPart_reflect_equivariant (v : FamilyState) :
    familyReflectVec (familyDoubletPart v) =
      familyDoubletPart (familyReflectVec v) := by
  funext i
  simp [familyDoubletPart, familySingletPart, familyReflectVec,
    familyReflect]
  field_simp
  ring

/-- Explicit spanning formula for the two-dimensional sum-zero sector.
    The two difference vectors are `e₀-e₁` and `e₁-e₂`. -/
theorem family_doublet_basis_coordinates (v : FamilyState)
    (hv : familyCoordinateSum v = 0) :
    v = v 0 • (familyBasis 0 - familyBasis 1) +
      (-v 2) • (familyBasis 1 - familyBasis 2) := by
  have hv1 : v 1 = -v 0 - v 2 := by
    dsimp [familyCoordinateSum] at hv
    linear_combination hv
  funext i
  fin_cases i <;> simp [familyBasis, hv1] <;> ring

/-- A vector in the sum-zero plane has unique coordinates in the two
    difference directions `e₀-e₁` and `e₁-e₂`. -/
theorem family_doublet_basis_coordinates_unique (a b : ℂ)
    (h : a • (familyBasis 0 - familyBasis 1) +
      b • (familyBasis 1 - familyBasis 2) = 0) :
    a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [familyBasis] at h0 h2
  constructor
  · exact h0
  · linear_combination h2

#print axioms massCommutatorCubeTrace_cycle_formula
#print axioms jarlskog_trace_factorization
#print axioms massCommutatorCubeTrace_zero_of_up_degeneracy
#print axioms familyCycleReverse_eq_entrywise_conjugates
#print axioms family_singlet_doublet_reconstruction
#print axioms family_doubletPart_sum_zero
#print axioms family_singletPart_rotate_invariant
#print axioms family_singletPart_reflect_invariant
#print axioms familyCoordinateSum_rotate
#print axioms familyCoordinateSum_reflect
#print axioms family_doubletPart_rotate_equivariant
#print axioms family_doubletPart_reflect_equivariant
#print axioms family_doublet_basis_coordinates
#print axioms family_doublet_basis_coordinates_unique

end Uroboraeus.Physics.Flavor

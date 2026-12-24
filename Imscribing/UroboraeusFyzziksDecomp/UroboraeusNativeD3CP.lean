import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNativeCPMixing

/-!
# Uroboraeus: D₃-isotypic decomposition of the native CP commutator

This module takes the actual native-derived commutator from
`UroboraeusNativeCPMixing` and decomposes it under the conjugation action of
D₃ on the three-family matrix space.

For the permutation representation on three families,
`End(1 ⊕ 2) ≃ 1^⊕2 ⊕ 1' ⊕ 2^⊕3`.
Accordingly, the matrix space splits into a two-dimensional invariant
isotypic part, a one-dimensional sign part, and a six-dimensional standard
isotypic part.  The two projections are the ordinary and sign-twisted
Reynolds averages over the six permutations.

The selected native CP witness has a useful feature: at `k = -1`, its
commutator's sign-isotypic component vanishes, while the full cubic trace is
still `-2976 * I`.  Thus the sign projection of the commutator is not the same
object as the native `120` Yukawa channel.  The module keeps these two notions
separate and evaluates the cubic invariant by its exact isotypic contributions.
-/

namespace Uroboraeus
namespace Physics
namespace NativeD3CP

open Matrix
open NativeCPMixing
open NativeMassMixing

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- The cycle `0 ↦ 1 ↦ 2 ↦ 0` generating the rotational subgroup of D₃. -/
def d3Next (i : FamilyIndex) : FamilyIndex :=
  if i = 0 then 1 else if i = 1 then 2 else 0

/-- The reflection fixing family `0` and exchanging families `1` and `2`. -/
def d3Swap (i : FamilyIndex) : FamilyIndex :=
  if i = 0 then 0 else if i = 1 then 2 else 1

def d3Next2 (i : FamilyIndex) : FamilyIndex := d3Next (d3Next i)
def d3NextAfterSwap (i : FamilyIndex) : FamilyIndex := d3Next (d3Swap i)
def d3Next2AfterSwap (i : FamilyIndex) : FamilyIndex :=
  d3Next (d3Next (d3Swap i))

/-- The cycle generator has order three. -/
theorem d3Next_order_three (i : FamilyIndex) :
    d3Next (d3Next (d3Next i)) = i := by
  fin_cases i <;> simp [d3Next]

/-- The reflection generator has order two. -/
theorem d3Swap_order_two (i : FamilyIndex) :
    d3Swap (d3Swap i) = i := by
  fin_cases i <;> simp [d3Swap]

/-- The generators satisfy `s r s = r⁻¹`, the defining dihedral relation. -/
theorem d3_dihedral_relation (i : FamilyIndex) :
    d3Swap (d3Next (d3Swap i)) = d3Next2 i := by
  fin_cases i <;> simp [d3Swap, d3Next, d3Next2]

/-- The six permutations in D₃, acting by simultaneous permutation of the
row and column family indices. -/
def d3Conjugate (σ : FamilyIndex → FamilyIndex) (A : FamilyMatrix) : FamilyMatrix :=
  fun i j => A (σ i) (σ j)

/-- Ordinary Reynolds projection onto the D₃-invariant matrix subspace. -/
noncomputable def d3InvariantAverage (A : FamilyMatrix) : FamilyMatrix :=
  (1 / 6 : ℂ) •
    (A
      + d3Conjugate d3Next A
      + d3Conjugate d3Next2 A
      + d3Conjugate d3Swap A
      + d3Conjugate d3NextAfterSwap A
      + d3Conjugate d3Next2AfterSwap A)

/-- Sign-twisted Reynolds projection onto the one-dimensional sign-isotypic
subspace of the D₃ conjugation representation. -/
noncomputable def d3SignAverage (A : FamilyMatrix) : FamilyMatrix :=
  (1 / 6 : ℂ) •
    (A
      + d3Conjugate d3Next A
      + d3Conjugate d3Next2 A
      - d3Conjugate d3Swap A
      - d3Conjugate d3NextAfterSwap A
      - d3Conjugate d3Next2AfterSwap A)

/-- The ordinary D₃-invariant component of the native mass commutator on the
one-parameter CP slice. -/
noncomputable def cpD3InvariantComponent (k : ℝ) : FamilyMatrix :=
  !![ 0, -(8 : ℂ) * Complex.I * (k : ℂ) / 3,
        -(8 : ℂ) * Complex.I * (k : ℂ) / 3;
      -(8 : ℂ) * Complex.I * (k : ℂ) / 3, 0,
        -(8 : ℂ) * Complex.I * (k : ℂ) / 3;
      -(8 : ℂ) * Complex.I * (k : ℂ) / 3,
        -(8 : ℂ) * Complex.I * (k : ℂ) / 3, 0 ]

/-- The sign-isotypic component of the native mass commutator. -/
noncomputable def cpD3SignComponent (k : ℝ) : FamilyMatrix :=
  let c : ℂ := (3 : ℂ) * (k : ℂ) * ((k : ℂ) + 1) / 4
  !![ 0, c, -c;
      -c, 0, c;
      c, -c, 0 ]

/-- The residual standard-isotypic component.  This is the six-dimensional
standard isotypic summand of `End(ℂ³)`, not a single chosen two-dimensional
copy. -/
noncomputable def cpD3StandardComponent (k : ℝ) : FamilyMatrix :=
  !![ 0,
        (k : ℂ) * (-3 * (k : ℂ) - 3 - 32 * Complex.I) / 6,
        5 * (k : ℂ) * (-3 * (k : ℂ) + 9 + 4 * Complex.I) / 12;
      (k : ℂ) * (3 * (k : ℂ) + 3 - 32 * Complex.I) / 6,
        -16 * Complex.I * (k : ℂ),
        (k : ℂ) * (-9 * (k : ℂ) + 51 + 44 * Complex.I) / 12;
      5 * (k : ℂ) * (3 * (k : ℂ) - 9 + 4 * Complex.I) / 12,
        (k : ℂ) * (9 * (k : ℂ) - 51 + 44 * Complex.I) / 12,
        16 * Complex.I * (k : ℂ) ]

/-- The three isotypic components reconstruct the native commutator. -/
theorem cpD3_isotypic_decomposition (k : ℝ) :
    cpMassCommutatorMatrix k =
      cpD3InvariantComponent k + cpD3SignComponent k +
        cpD3StandardComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cpMassCommutatorMatrix, cpD3InvariantComponent,
      cpD3SignComponent, cpD3StandardComponent] <;>
    push_cast <;> ring

/-- The ordinary Reynolds average is exactly the invariant component. -/
theorem d3InvariantAverage_cpMassCommutator (k : ℝ) :
    d3InvariantAverage (cpMassCommutatorMatrix k) =
      cpD3InvariantComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d3InvariantAverage, d3Conjugate, d3Next, d3Swap,
      d3Next2, d3NextAfterSwap, d3Next2AfterSwap,
      cpMassCommutatorMatrix, cpD3InvariantComponent] <;>
    push_cast <;> ring

/-- The sign-twisted Reynolds average is exactly the sign component. -/
theorem d3SignAverage_cpMassCommutator (k : ℝ) :
    d3SignAverage (cpMassCommutatorMatrix k) = cpD3SignComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d3SignAverage, d3Conjugate, d3Next, d3Swap,
      d3Next2, d3NextAfterSwap, d3Next2AfterSwap,
      cpMassCommutatorMatrix, cpD3SignComponent] <;>
    push_cast <;> ring

/-- A matrix lies in the standard-isotypic summand of the conjugation
representation exactly when both its trivial and sign Reynolds projections
vanish. -/
def IsD3StandardIsotypic (A : FamilyMatrix) : Prop :=
  d3InvariantAverage A = 0 ∧ d3SignAverage A = 0

/-- The residual is precisely the standard-isotypic component. -/
theorem d3StandardComponent_eq_residual (k : ℝ) :
    cpD3StandardComponent k =
      cpMassCommutatorMatrix k - cpD3InvariantComponent k -
        cpD3SignComponent k := by
  rw [cpD3_isotypic_decomposition]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  abel

/-- The standard-isotypic component has zero ordinary Reynolds projection. -/
theorem d3InvariantAverage_standard_zero (k : ℝ) :
    d3InvariantAverage (cpD3StandardComponent k) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d3InvariantAverage, d3Conjugate, d3Next, d3Swap,
      d3Next2, d3NextAfterSwap, d3Next2AfterSwap,
      cpD3StandardComponent] <;>
    push_cast <;> ring

/-- The standard-isotypic component has zero sign-twisted Reynolds
projection. -/
theorem d3SignAverage_standard_zero (k : ℝ) :
    d3SignAverage (cpD3StandardComponent k) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d3SignAverage, d3Conjugate, d3Next, d3Swap,
      d3Next2, d3NextAfterSwap, d3Next2AfterSwap,
      cpD3StandardComponent] <;>
    push_cast <;> ring

/-- The computed residual belongs to the standard-isotypic component. -/
theorem cpD3StandardComponent_isStandardIsotypic (k : ℝ) :
    IsD3StandardIsotypic (cpD3StandardComponent k) := by
  exact ⟨d3InvariantAverage_standard_zero k,
    d3SignAverage_standard_zero k⟩

/-- The invariant component is fixed by the generating cycle. -/
theorem cpD3Invariant_rotation_fixed (k : ℝ) :
    d3Conjugate d3Next (cpD3InvariantComponent k) =
      cpD3InvariantComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3Conjugate, d3Next, cpD3InvariantComponent, Matrix.of_apply] <;>
    norm_num

/-- The invariant component is fixed by the generating reflection. -/
theorem cpD3Invariant_reflection_fixed (k : ℝ) :
    d3Conjugate d3Swap (cpD3InvariantComponent k) =
      cpD3InvariantComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3Conjugate, d3Swap, cpD3InvariantComponent, Matrix.of_apply] <;>
    norm_num

/-- The sign component is fixed by the cycle. -/
theorem cpD3Sign_rotation_fixed (k : ℝ) :
    d3Conjugate d3Next (cpD3SignComponent k) =
      cpD3SignComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3Conjugate, d3Next, cpD3SignComponent, Matrix.of_apply] <;>
    norm_num

/-- The sign component changes sign under the reflection. -/
theorem cpD3Sign_reflection_anti (k : ℝ) :
    d3Conjugate d3Swap (cpD3SignComponent k) =
      -cpD3SignComponent k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d3Conjugate, d3Swap, cpD3SignComponent, Matrix.of_apply] <;>
    norm_num <;> ring

/-- The cubic trace contribution with two sign components and one invariant
component. -/
noncomputable def cpD3TraceSignSignInvariant (k : ℝ) : ℂ :=
  Matrix.trace (cpD3SignComponent k * cpD3SignComponent k *
      cpD3InvariantComponent k) +
    Matrix.trace (cpD3SignComponent k * cpD3InvariantComponent k *
      cpD3SignComponent k) +
    Matrix.trace (cpD3InvariantComponent k * cpD3SignComponent k *
      cpD3SignComponent k)

/-- The cubic trace contribution with one sign component and two standard
isotypic components. -/
noncomputable def cpD3TraceSignStandardStandard (k : ℝ) : ℂ :=
  Matrix.trace (cpD3SignComponent k * cpD3StandardComponent k *
      cpD3StandardComponent k) +
    Matrix.trace (cpD3StandardComponent k * cpD3SignComponent k *
      cpD3StandardComponent k) +
    Matrix.trace (cpD3StandardComponent k * cpD3StandardComponent k *
      cpD3SignComponent k)

/-- The cubic trace contribution with one invariant and two standard
isotypic components. -/
noncomputable def cpD3TraceInvariantStandardStandard (k : ℝ) : ℂ :=
  Matrix.trace (cpD3InvariantComponent k * cpD3StandardComponent k *
      cpD3StandardComponent k) +
    Matrix.trace (cpD3StandardComponent k * cpD3InvariantComponent k *
      cpD3StandardComponent k) +
    Matrix.trace (cpD3StandardComponent k * cpD3StandardComponent k *
      cpD3InvariantComponent k)

/-- The invariant-component cubic trace. -/
noncomputable def cpD3TraceInvariantCube (k : ℝ) : ℂ :=
  Matrix.trace (cpD3InvariantComponent k * cpD3InvariantComponent k *
      cpD3InvariantComponent k)

/-- The standard-isotypic cubic trace. -/
noncomputable def cpD3TraceStandardCube (k : ℝ) : ℂ :=
  Matrix.trace (cpD3StandardComponent k * cpD3StandardComponent k *
      cpD3StandardComponent k)

/-- Exact sign-sign-invariant contribution. -/
theorem cpD3TraceSignSignInvariant_eq (k : ℝ) :
    cpD3TraceSignSignInvariant k =
      -27 * Complex.I * (k : ℂ)^3 * ((k + 1 : ℝ)^2 : ℂ) := by
  simp [cpD3TraceSignSignInvariant, cpD3SignComponent,
    cpD3InvariantComponent, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- Exact sign-standard-standard contribution. -/
theorem cpD3TraceSignStandardStandard_eq (k : ℝ) :
    cpD3TraceSignStandardStandard k =
      -45 * Complex.I * (k : ℂ)^3 *
        (((k + 1) * (3 * k - 4) : ℝ) : ℂ) := by
  simp [cpD3TraceSignStandardStandard, cpD3SignComponent,
    cpD3StandardComponent, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  push_cast <;> ring_nf <;> norm_num [Complex.I_pow_three] <;> ring

set_option maxHeartbeats 1000000 in
/-- Exact invariant-standard-standard contribution. -/
theorem cpD3TraceInvariantStandardStandard_eq (k : ℝ) :
    cpD3TraceInvariantStandardStandard k =
      Complex.I * (k : ℂ)^3 *
        (((57 * k^2 - 366 * k + 5081 : ℝ) : ℂ) / 3) := by
  simp [cpD3TraceInvariantStandardStandard, cpD3InvariantComponent,
    cpD3StandardComponent, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  push_cast <;> ring_nf <;> norm_num [Complex.I_pow_three] <;> ring

/-- Exact cubic trace of the invariant component. -/
theorem cpD3TraceInvariantCube_eq (k : ℝ) :
    cpD3TraceInvariantCube k =
      (1024 : ℂ) * Complex.I * (k : ℂ)^3 / 9 := by
  simp [cpD3TraceInvariantCube, cpD3InvariantComponent,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  push_cast <;> ring_nf <;> norm_num [Complex.I_pow_three] <;> ring

/-- Exact cubic trace of the standard-isotypic component. -/
theorem cpD3TraceStandardCube_eq (k : ℝ) :
    cpD3TraceStandardCube k =
      -Complex.I * (k : ℂ)^3 *
        (((387 * k^2 - 2016 * k - 11651 : ℝ) : ℂ) / 9) := by
  simp [cpD3TraceStandardCube, cpD3StandardComponent,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  push_cast <;> ring_nf <;> norm_num [Complex.I_pow_three] <;> ring

set_option maxHeartbeats 1000000 in
/-- Exact decomposition of the native commutator's cubic trace into its
D₃-isotypic invariant contractions.  All other cubic contractions vanish. -/
theorem cpD3Trace_isotypic_decomposition (k : ℝ) :
    Matrix.trace (cpMassCommutatorMatrix k * cpMassCommutatorMatrix k *
      cpMassCommutatorMatrix k) =
        cpD3TraceInvariantCube k +
        cpD3TraceSignSignInvariant k +
        cpD3TraceSignStandardStandard k +
        cpD3TraceInvariantStandardStandard k +
        cpD3TraceStandardCube k := by
  rw [cpD3_isotypic_decomposition]
  simp [cpD3TraceInvariantCube, cpD3TraceSignSignInvariant,
    cpD3TraceSignStandardStandard, cpD3TraceInvariantStandardStandard,
    cpD3TraceStandardCube, cpD3InvariantComponent, cpD3SignComponent,
    cpD3StandardComponent, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  push_cast
  ring

/-- The five exact isotypic contributions sum to the native polynomial
`-93 i k^3 (2 k^2 - k - 35)`. -/
theorem cpD3Trace_isotypic_polynomial (k : ℝ) :
    cpD3TraceInvariantCube k +
        cpD3TraceSignSignInvariant k +
        cpD3TraceSignStandardStandard k +
        cpD3TraceInvariantStandardStandard k +
        cpD3TraceStandardCube k =
      (-93 : ℂ) * Complex.I * (k : ℂ)^3 *
        ((2 * k^2 - k - 35 : ℝ) : ℂ) := by
  rw [cpD3TraceInvariantCube_eq,
    cpD3TraceSignSignInvariant_eq,
    cpD3TraceSignStandardStandard_eq,
    cpD3TraceInvariantStandardStandard_eq,
    cpD3TraceStandardCube_eq]
  push_cast
  ring

/-- The isotypic trace decomposition applies to the actual native commutator,
not merely the closed-form display matrix. -/
theorem nativeCPTrace_eq_d3Isotypic (k : ℝ) :
    nativeCPTrace k =
        cpD3TraceInvariantCube k +
        cpD3TraceSignSignInvariant k +
        cpD3TraceSignStandardStandard k +
        cpD3TraceInvariantStandardStandard k +
        cpD3TraceStandardCube k := by
  rw [nativeCPTrace, cpMassCommutator_eq,
    cpD3Trace_isotypic_decomposition]

/-- At the concrete witness `k = -1`, the commutator has no sign-isotypic
component, despite the nonzero native `120` Yukawa coefficient. -/
theorem cpD3SignComponent_at_minus_one_zero :
    cpD3SignComponent (-1) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cpD3SignComponent]

/-- The CP-odd trace at `k = -1` is entirely the sum of the invariant and
standard-isotypic cubic contractions; the sign-sector terms vanish. -/
theorem nativeCPTrace_at_minus_one_invariant_standard_only :
    nativeCPTrace (-1) =
      cpD3TraceInvariantCube (-1) +
        cpD3TraceInvariantStandardStandard (-1) +
        cpD3TraceStandardCube (-1) := by
  rw [nativeCPTrace_eq_d3Isotypic]
  simp [cpD3TraceSignSignInvariant, cpD3TraceSignStandardStandard,
    cpD3SignComponent_at_minus_one_zero]

/-- Exact invariant-sector cubic contribution at the witness. -/
theorem cpD3TraceInvariantCube_at_minus_one :
    cpD3TraceInvariantCube (-1) = -(1024 : ℂ) * Complex.I / 9 := by
  rw [cpD3TraceInvariantCube_eq]
  norm_num <;> ring

/-- Exact invariant-standard-standard contribution at the witness. -/
theorem cpD3TraceInvariantStandardStandard_at_minus_one :
    cpD3TraceInvariantStandardStandard (-1) =
      -(5504 : ℂ) * Complex.I / 3 := by
  rw [cpD3TraceInvariantStandardStandard_eq]
  norm_num <;> ring

/-- Exact standard-isotypic cubic contribution at the witness. -/
theorem cpD3TraceStandardCube_at_minus_one :
    cpD3TraceStandardCube (-1) = -(9248 : ℂ) * Complex.I / 9 := by
  rw [cpD3TraceStandardCube_eq]
  norm_num <;> ring

/-- The three nonzero contributions at `k = -1` sum to the established
native CP witness `-2976 i`. -/
theorem nativeCPTrace_at_minus_one_from_D3_components :
    nativeCPTrace (-1) = -(2976 : ℂ) * Complex.I := by
  rw [nativeCPTrace_at_minus_one_invariant_standard_only,
    cpD3TraceInvariantCube_at_minus_one,
    cpD3TraceInvariantStandardStandard_at_minus_one,
    cpD3TraceStandardCube_at_minus_one]
  norm_num <;> ring

/-- The sign-isotypic commutator projection and the native Yukawa `120`
channel are distinct: at the CP witness the former is zero and the latter is
nonzero. -/
theorem cpD3SignProjection_not_native120_channel :
    cpD3SignComponent (-1) = 0 ∧
      cpDown120Channel (-1) ≠ 0 := by
  exact ⟨cpD3SignComponent_at_minus_one_zero,
    cpDown120_at_minus_one_ne_zero⟩

#print axioms d3Next_order_three
#print axioms d3Swap_order_two
#print axioms d3_dihedral_relation
#print axioms cpD3_isotypic_decomposition
#print axioms d3InvariantAverage_cpMassCommutator
#print axioms d3SignAverage_cpMassCommutator
#print axioms d3StandardComponent_eq_residual
#print axioms d3InvariantAverage_standard_zero
#print axioms d3SignAverage_standard_zero
#print axioms cpD3StandardComponent_isStandardIsotypic
#print axioms cpD3Invariant_rotation_fixed
#print axioms cpD3Invariant_reflection_fixed
#print axioms cpD3Sign_rotation_fixed
#print axioms cpD3Sign_reflection_anti
#print axioms cpD3TraceSignSignInvariant_eq
#print axioms cpD3TraceSignStandardStandard_eq
#print axioms cpD3TraceInvariantStandardStandard_eq
#print axioms cpD3TraceInvariantCube_eq
#print axioms cpD3TraceStandardCube_eq
#print axioms cpD3Trace_isotypic_decomposition
#print axioms cpD3Trace_isotypic_polynomial
#print axioms nativeCPTrace_eq_d3Isotypic
#print axioms cpD3SignComponent_at_minus_one_zero
#print axioms nativeCPTrace_at_minus_one_invariant_standard_only
#print axioms cpD3TraceInvariantCube_at_minus_one
#print axioms cpD3TraceInvariantStandardStandard_at_minus_one
#print axioms cpD3TraceStandardCube_at_minus_one
#print axioms nativeCPTrace_at_minus_one_from_D3_components
#print axioms cpD3SignProjection_not_native120_channel

end NativeD3CP
end Physics
end Uroboraeus

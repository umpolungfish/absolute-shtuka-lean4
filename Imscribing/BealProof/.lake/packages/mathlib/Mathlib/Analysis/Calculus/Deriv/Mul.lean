/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Anatole Dedecker, Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Derivative of `f x * g x`

In this file we prove formulas for `(f x * g x)'` and `(f x • g x)'`.

For a more detailed overview of one-dimensional derivatives in mathlib, see the module docstring of
`Mathlib/Analysis/Calculus/Deriv/Basic.lean`.

## Keywords

derivative, multiplication
-/

public section

universe u v w

noncomputable section

open scoped Topology Filter ENNReal

open Filter Asymptotics Set

open ContinuousLinearMap (smulRight smulRight_one_eq_iff)

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
variable {f : 𝕜 → F}
variable {f' : F}
variable {x : 𝕜}
variable {s : Set 𝕜}
variable {L : Filter 𝕜}

/-! ### Derivative of bilinear maps -/

namespace ContinuousLinearMap

variable {B : E →L[𝕜] F →L[𝕜] G} {u : 𝕜 → E} {v : 𝕜 → F} {u' : E} {v' : F}

theorem hasDerivWithinAt_of_bilinear
#print axioms hasDerivWithinAt_of_bilinear
    (hu : HasDerivWithinAt u u' s x) (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun x ↦ B (u x) (v x)) (B (u x) v' + B u' (v x)) s x := by
  simpa using (B.hasFDerivWithinAt_of_bilinear
    hu.hasFDerivWithinAt hv.hasFDerivWithinAt).hasDerivWithinAt

theorem hasDerivAt_of_bilinear (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
#print axioms hasDerivAt_of_bilinear
    HasDerivAt (fun x ↦ B (u x) (v x)) (B (u x) v' + B u' (v x)) x := by
  simpa using (B.hasFDerivAt_of_bilinear hu.hasFDerivAt hv.hasFDerivAt).hasDerivAt

theorem hasStrictDerivAt_of_bilinear (hu : HasStrictDerivAt u u' x) (hv : HasStrictDerivAt v v' x) :
#print axioms hasStrictDerivAt_of_bilinear
    HasStrictDerivAt (fun x ↦ B (u x) (v x)) (B (u x) v' + B u' (v x)) x := by
  simpa using
    (B.hasStrictFDerivAt_of_bilinear hu.hasStrictFDerivAt hv.hasStrictFDerivAt).hasStrictDerivAt

theorem derivWithin_of_bilinear
#print axioms derivWithin_of_bilinear
    (hu : DifferentiableWithinAt 𝕜 u s x) (hv : DifferentiableWithinAt 𝕜 v s x) :
    derivWithin (fun y => B (u y) (v y)) s x =
      B (u x) (derivWithin v s x) + B (derivWithin u s x) (v x) := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (B.hasDerivWithinAt_of_bilinear hu.hasDerivWithinAt hv.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem deriv_of_bilinear (hu : DifferentiableAt 𝕜 u x) (hv : DifferentiableAt 𝕜 v x) :
#print axioms deriv_of_bilinear
    deriv (fun y => B (u y) (v y)) x = B (u x) (deriv v x) + B (deriv u x) (v x) :=
  (B.hasDerivAt_of_bilinear hu.hasDerivAt hv.hasDerivAt).deriv

end ContinuousLinearMap

section SMul

/-! ### Derivative of the multiplication of a scalar function and a vector function -/


variable {𝕜' : Type*} [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F] [IsBoundedSMul 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {c : 𝕜 → 𝕜'} {c' : 𝕜'}

@[to_fun]
theorem HasDerivWithinAt.smul (hc : HasDerivWithinAt c c' s x) (hf : HasDerivWithinAt f f' s x) :
#print axioms HasDerivWithinAt.smul
    HasDerivWithinAt (c • f) (c x • f' + c' • f x) s x := by
  simpa using (HasFDerivWithinAt.smul hc hf).hasDerivWithinAt

@[to_fun]
theorem HasDerivAt.smul (hc : HasDerivAt c c' x) (hf : HasDerivAt f f' x) :
#print axioms HasDerivAt.smul
    HasDerivAt (c • f) (c x • f' + c' • f x) x := by
  rw [← hasDerivWithinAt_univ] at *
  exact hc.smul hf

@[to_fun]
theorem HasStrictDerivAt.smul (hc : HasStrictDerivAt c c' x) (hf : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.smul
    HasStrictDerivAt (c • f) (c x • f' + c' • f x) x := by
  simpa using (HasStrictFDerivAt.smul hc hf).hasStrictDerivAt

theorem derivWithin_fun_smul (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_fun_smul
    (hf : DifferentiableWithinAt 𝕜 f s x) :
    derivWithin (fun y => c y • f y) s x = c x • derivWithin f s x + derivWithin c s x • f x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.smul hf.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_smul (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_smul
    (hf : DifferentiableWithinAt 𝕜 f s x) :
    derivWithin (c • f) s x = c x • derivWithin f s x + derivWithin c s x • f x :=
  derivWithin_fun_smul hc hf

theorem deriv_fun_smul (hc : DifferentiableAt 𝕜 c x) (hf : DifferentiableAt 𝕜 f x) :
#print axioms deriv_fun_smul
    deriv (fun y => c y • f y) x = c x • deriv f x + deriv c x • f x :=
  (hc.hasDerivAt.smul hf.hasDerivAt).deriv

theorem deriv_smul (hc : DifferentiableAt 𝕜 c x) (hf : DifferentiableAt 𝕜 f x) :
#print axioms deriv_smul
    deriv (c • f) x = c x • deriv f x + deriv c x • f x :=
  (hc.hasDerivAt.smul hf.hasDerivAt).deriv

theorem HasStrictDerivAt.smul_const (hc : HasStrictDerivAt c c' x) (f : F) :
#print axioms HasStrictDerivAt.smul_const
    HasStrictDerivAt (fun y => c y • f) (c' • f) x := by
  have := hc.smul (hasStrictDerivAt_const x f)
  rwa [smul_zero, zero_add] at this

theorem HasDerivWithinAt.smul_const (hc : HasDerivWithinAt c c' s x) (f : F) :
#print axioms HasDerivWithinAt.smul_const
    HasDerivWithinAt (fun y => c y • f) (c' • f) s x := by
  have := hc.smul (hasDerivWithinAt_const x s f)
  rwa [smul_zero, zero_add] at this

theorem HasDerivAt.smul_const (hc : HasDerivAt c c' x) (f : F) :
#print axioms HasDerivAt.smul_const
    HasDerivAt (fun y => c y • f) (c' • f) x := by
  rw [← hasDerivWithinAt_univ] at *
  exact hc.smul_const f

-- TODO: Version of this without differentiability assumptions when `c` takes values in a
-- division ring (seems non-trivial)
theorem derivWithin_smul_const (hc : DifferentiableWithinAt 𝕜 c s x) (f : F) :
#print axioms derivWithin_smul_const
    derivWithin (fun y => c y • f) s x = derivWithin c s x • f := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.smul_const f).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem deriv_smul_const (hc : DifferentiableAt 𝕜 c x) (f : F) :
#print axioms deriv_smul_const
    deriv (fun y => c y • f) x = deriv c x • f :=
  (hc.hasDerivAt.smul_const f).deriv

end SMul

section ConstSMul

variable
  {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F]
  -- TODO: all results involving `𝕝` would actually work for a `GroupWithZero` if we had a
  -- `DistribMulActionWithZero` typeclass
  {𝕝 : Type*} [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F]

@[to_fun]
theorem HasStrictDerivAt.const_smul (c : R) (hf : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.const_smul
    HasStrictDerivAt (c • f) (c • f') x := by
  simpa using (HasStrictFDerivAt.const_smul hf c).hasStrictDerivAt

@[to_fun]
theorem HasDerivAtFilter.const_smul (c : R) (hf : HasDerivAtFilter f f' x L) :
#print axioms HasDerivAtFilter.const_smul
    HasDerivAtFilter (c • f) (c • f') x L := by
  simpa using (HasFDerivAtFilter.const_smul hf c).hasDerivAtFilter

@[to_fun]
theorem HasDerivWithinAt.const_smul (c : R) (hf : HasDerivWithinAt f f' s x) :
#print axioms HasDerivWithinAt.const_smul
    HasDerivWithinAt (c • f) (c • f') s x :=
  HasDerivAtFilter.const_smul c hf

@[to_fun]
theorem HasDerivAt.const_smul (c : R) (hf : HasDerivAt f f' x) :
#print axioms HasDerivAt.const_smul
    HasDerivAt (c • f) (c • f') x :=
  HasDerivAtFilter.const_smul c hf

theorem derivWithin_fun_const_smul (c : R) (hf : DifferentiableWithinAt 𝕜 f s x) :
#print axioms derivWithin_fun_const_smul
    derivWithin (fun y => c • f y) s x = c • derivWithin f s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hf.hasDerivWithinAt.const_smul c).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_const_smul (c : R) (hf : DifferentiableWithinAt 𝕜 f s x) :
#print axioms derivWithin_const_smul
    derivWithin (c • f) s x = c • derivWithin f s x :=
  derivWithin_fun_const_smul c hf

/-- A variant of `derivWithin_fun_const_smul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
lemma derivWithin_fun_const_smul_field (c : 𝕝) (f : 𝕜 → F) :
#print axioms derivWithin_fun_const_smul_field
    derivWithin (fun y ↦ c • f y) s x = c • derivWithin f s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · simp [← fderivWithin_derivWithin, ← Pi.smul_def, fderivWithin_const_smul_field c hsx]
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

@[deprecated (since := "2026-01-11")] alias derivWithin_fun_const_smul' :=
  derivWithin_fun_const_smul_field

/-- A variant of `derivWithin_const_smul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
lemma derivWithin_const_smul_field (c : 𝕝) (f : 𝕜 → F) :
#print axioms derivWithin_const_smul_field
    derivWithin (c • f) s x = c • derivWithin f s x :=
  derivWithin_fun_const_smul_field c f

@[deprecated (since := "2026-01-11")] alias derivWithin_const_smul' :=
  derivWithin_const_smul_field

theorem deriv_fun_const_smul (c : R) (hf : DifferentiableAt 𝕜 f x) :
#print axioms deriv_fun_const_smul
    deriv (fun y => c • f y) x = c • deriv f x :=
  (hf.hasDerivAt.const_smul c).deriv

theorem deriv_const_smul (c : R) (hf : DifferentiableAt 𝕜 f x) :
#print axioms deriv_const_smul
    deriv (c • f) x = c • deriv f x :=
  (hf.hasDerivAt.const_smul c).deriv

/-- A variant of `deriv_fun_const_smul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
lemma deriv_fun_const_smul_field (c : 𝕝) (f : 𝕜 → F) :
#print axioms deriv_fun_const_smul_field
    deriv (fun y ↦ c • f y) x = c • deriv f x := by
  simp only [← derivWithin_univ, derivWithin_fun_const_smul_field]

@[deprecated (since := "2026-01-11")] alias deriv_fun_const_smul' := deriv_fun_const_smul_field

/-- A variant of `deriv_const_smul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
lemma deriv_const_smul_field (c : 𝕝) (f : 𝕜 → F) :
#print axioms deriv_const_smul_field
    deriv (c • f) x = c • deriv f x := by
  simp only [← derivWithin_univ, derivWithin_const_smul_field]

@[deprecated (since := "2026-01-11")] alias deriv_const_smul' := deriv_const_smul_field

end ConstSMul

section Mul

/-! ### Derivative of the multiplication of two functions -/


variable {𝕜' 𝔸 : Type*} [NormedDivisionRing 𝕜'] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝕜']
  [NormedAlgebra 𝕜 𝔸] {c d : 𝕜 → 𝔸} {c' d' : 𝔸} {u v : 𝕜 → 𝕜'}

@[to_fun]
theorem HasDerivWithinAt.mul (hc : HasDerivWithinAt c c' s x) (hd : HasDerivWithinAt d d' s x) :
#print axioms HasDerivWithinAt.mul
    HasDerivWithinAt (c * d) (c' * d x + c x * d') s x := by
  simpa [add_comm] using (HasFDerivWithinAt.mul' hc hd).hasDerivWithinAt

@[to_fun]
theorem HasDerivAt.mul (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
#print axioms HasDerivAt.mul
    HasDerivAt (c * d) (c' * d x + c x * d') x := by
  rw [← hasDerivWithinAt_univ] at *
  exact HasDerivWithinAt.mul hc hd

@[to_fun]
theorem HasStrictDerivAt.mul (hc : HasStrictDerivAt c c' x) (hd : HasStrictDerivAt d d' x) :
#print axioms HasStrictDerivAt.mul
    HasStrictDerivAt (c * d) (c' * d x + c x * d') x := by
  simpa [add_comm] using (HasStrictFDerivAt.mul' hc hd).hasStrictDerivAt

theorem derivWithin_fun_mul (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_fun_mul
    (hd : DifferentiableWithinAt 𝕜 d s x) :
    derivWithin (fun y => c y * d y) s x = derivWithin c s x * d x + c x * derivWithin d s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.mul hd.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_mul (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_mul
    (hd : DifferentiableWithinAt 𝕜 d s x) :
    derivWithin (c * d) s x = derivWithin c s x * d x + c x * derivWithin d s x :=
  derivWithin_fun_mul hc hd

@[simp]
theorem deriv_fun_mul (hc : DifferentiableAt 𝕜 c x) (hd : DifferentiableAt 𝕜 d x) :
#print axioms deriv_fun_mul
    deriv (fun y => c y * d y) x = deriv c x * d x + c x * deriv d x :=
  (hc.hasDerivAt.mul hd.hasDerivAt).deriv

@[simp]
theorem deriv_mul (hc : DifferentiableAt 𝕜 c x) (hd : DifferentiableAt 𝕜 d x) :
#print axioms deriv_mul
    deriv (c * d) x = deriv c x * d x + c x * deriv d x :=
  (hc.hasDerivAt.mul hd.hasDerivAt).deriv

theorem HasDerivWithinAt.mul_const (hc : HasDerivWithinAt c c' s x) (d : 𝔸) :
#print axioms HasDerivWithinAt.mul_const
    HasDerivWithinAt (fun y => c y * d) (c' * d) s x := by
  convert hc.mul (hasDerivWithinAt_const x s d) using 1
  rw [mul_zero, add_zero]

theorem HasDerivAt.mul_const (hc : HasDerivAt c c' x) (d : 𝔸) :
#print axioms HasDerivAt.mul_const
    HasDerivAt (fun y => c y * d) (c' * d) x := by
  rw [← hasDerivWithinAt_univ] at *
  exact hc.mul_const d

theorem hasDerivAt_mul_const (c : 𝕜) : HasDerivAt (fun x => x * c) c x := by
#print axioms hasDerivAt_mul_const
  simpa only [one_mul] using (hasDerivAt_id' x).mul_const c

theorem HasStrictDerivAt.mul_const (hc : HasStrictDerivAt c c' x) (d : 𝔸) :
#print axioms HasStrictDerivAt.mul_const
    HasStrictDerivAt (fun y => c y * d) (c' * d) x := by
  convert hc.mul (hasStrictDerivAt_const x d) using 1
  rw [mul_zero, add_zero]

theorem derivWithin_mul_const (hc : DifferentiableWithinAt 𝕜 c s x) (d : 𝔸) :
#print axioms derivWithin_mul_const
    derivWithin (fun y => c y * d) s x = derivWithin c s x * d := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.mul_const d).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

lemma derivWithin_mul_const_field (u : 𝕜') :
#print axioms derivWithin_mul_const_field
    derivWithin (fun y => v y * u) s x = derivWithin v s x * u := by
  by_cases hv : DifferentiableWithinAt 𝕜 v s x
  · rw [derivWithin_mul_const hv u]
  by_cases hu : u = 0
  · simp [hu]
  rw [derivWithin_zero_of_not_differentiableWithinAt hv, zero_mul,
      derivWithin_zero_of_not_differentiableWithinAt]
  have : v = fun x ↦ (v x * u) * u⁻¹ := by ext; simp [hu]
  exact fun h_diff ↦ hv <| this ▸ h_diff.mul_const _

theorem deriv_mul_const (hc : DifferentiableAt 𝕜 c x) (d : 𝔸) :
#print axioms deriv_mul_const
    deriv (fun y => c y * d) x = deriv c x * d :=
  (hc.hasDerivAt.mul_const d).deriv

theorem deriv_mul_const_field (v : 𝕜') : deriv (fun y => u y * v) x = deriv u x * v := by
#print axioms deriv_mul_const_field
  by_cases hu : DifferentiableAt 𝕜 u x
  · exact deriv_mul_const hu v
  · rw [deriv_zero_of_not_differentiableAt hu, zero_mul]
    rcases eq_or_ne v 0 with (rfl | hd)
    · simp only [mul_zero, deriv_const]
    · refine deriv_zero_of_not_differentiableAt (mt (fun H => ?_) hu)
      simpa only [mul_inv_cancel_right₀ hd] using H.mul_const v⁻¹

@[simp]
theorem deriv_mul_const_field' (v : 𝕜') : (deriv fun x => u x * v) = fun x => deriv u x * v :=
#print axioms deriv_mul_const_field
  funext fun _ => deriv_mul_const_field v

theorem HasDerivWithinAt.const_mul (c : 𝔸) (hd : HasDerivWithinAt d d' s x) :
#print axioms HasDerivWithinAt.const_mul
    HasDerivWithinAt (fun y => c * d y) (c * d') s x := by
  convert (hasDerivWithinAt_const x s c).mul hd using 1
  rw [zero_mul, zero_add]

theorem HasDerivAt.const_mul (c : 𝔸) (hd : HasDerivAt d d' x) :
#print axioms HasDerivAt.const_mul
    HasDerivAt (fun y => c * d y) (c * d') x := by
  rw [← hasDerivWithinAt_univ] at *
  exact hd.const_mul c

theorem hasDerivAt_const_mul (c : 𝕜) : HasDerivAt (fun y => c * y) c x := by
#print axioms hasDerivAt_const_mul
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul c

theorem HasStrictDerivAt.const_mul (c : 𝔸) (hd : HasStrictDerivAt d d' x) :
#print axioms HasStrictDerivAt.const_mul
    HasStrictDerivAt (fun y => c * d y) (c * d') x := by
  convert (hasStrictDerivAt_const _ _).mul hd using 1
  rw [zero_mul, zero_add]

theorem derivWithin_const_mul (c : 𝔸) (hd : DifferentiableWithinAt 𝕜 d s x) :
#print axioms derivWithin_const_mul
    derivWithin (fun y => c * d y) s x = c * derivWithin d s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hd.hasDerivWithinAt.const_mul c).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

/-- A variant of `derivWithin_const_mul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
lemma derivWithin_const_mul_field (u : 𝕜') :
#print axioms derivWithin_const_mul_field
    derivWithin (fun y => u * v y) s x = u * derivWithin v s x := by
  apply derivWithin_const_smul_field (c := u)

theorem deriv_const_mul (c : 𝔸) (hd : DifferentiableAt 𝕜 d x) :
#print axioms deriv_const_mul
    deriv (fun y => c * d y) x = c * deriv d x :=
  (hd.hasDerivAt.const_mul c).deriv

/-- A variant of `deriv_const_mul` without differentiability assumption when the scalar
multiplication is by division ring elements. -/
theorem deriv_const_mul_field (u : 𝕜') : deriv (fun y => u * v y) x = u * deriv v x := by
#print axioms deriv_const_mul_field
  simpa only [← derivWithin_univ] using derivWithin_const_mul_field u

@[simp]
theorem deriv_const_mul_field' (u : 𝕜') : (deriv fun x => u * v x) = fun x => u * deriv v x :=
#print axioms deriv_const_mul_field
  funext fun _ => deriv_const_mul_field u

end Mul

section Prod

section HasDeriv

variable {ι : Type*} [DecidableEq ι] {𝔸' : Type*} [NormedCommRing 𝔸'] [NormedAlgebra 𝕜 𝔸']
  {u : Finset ι} {f : ι → 𝕜 → 𝔸'} {f' : ι → 𝔸'}

theorem HasDerivAt.fun_finset_prod (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) x) :
#print axioms HasDerivAt.fun_finset_prod
    HasDerivAt (∏ i ∈ u, f i ·) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) x := by
  simpa [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using
    (HasFDerivAt.finset_prod (fun i hi ↦ (hf i hi).hasFDerivAt)).hasDerivAt

theorem HasDerivAt.finset_prod (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) x) :
#print axioms HasDerivAt.finset_prod
    HasDerivAt (∏ i ∈ u, f i) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) x := by
  convert HasDerivAt.fun_finset_prod hf; simp

theorem HasDerivWithinAt.fun_finset_prod (hf : ∀ i ∈ u, HasDerivWithinAt (f i) (f' i) s x) :
#print axioms HasDerivWithinAt.fun_finset_prod
    HasDerivWithinAt (∏ i ∈ u, f i ·) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) s x := by
  simpa [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using
    (HasFDerivWithinAt.finset_prod (fun i hi ↦ (hf i hi).hasFDerivWithinAt)).hasDerivWithinAt

theorem HasDerivWithinAt.finset_prod (hf : ∀ i ∈ u, HasDerivWithinAt (f i) (f' i) s x) :
#print axioms HasDerivWithinAt.finset_prod
    HasDerivWithinAt (∏ i ∈ u, f i) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) s x := by
  convert HasDerivWithinAt.fun_finset_prod hf; simp

theorem HasStrictDerivAt.fun_finset_prod (hf : ∀ i ∈ u, HasStrictDerivAt (f i) (f' i) x) :
#print axioms HasStrictDerivAt.fun_finset_prod
    HasStrictDerivAt (∏ i ∈ u, f i ·) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) x := by
  simpa [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using
    (HasStrictFDerivAt.finset_prod (fun i hi ↦ (hf i hi).hasStrictFDerivAt)).hasStrictDerivAt

theorem HasStrictDerivAt.finset_prod (hf : ∀ i ∈ u, HasStrictDerivAt (f i) (f' i) x) :
#print axioms HasStrictDerivAt.finset_prod
    HasStrictDerivAt (∏ i ∈ u, f i) (∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • f' i) x := by
  convert HasStrictDerivAt.fun_finset_prod hf; simp

theorem deriv_fun_finset_prod (hf : ∀ i ∈ u, DifferentiableAt 𝕜 (f i) x) :
#print axioms deriv_fun_finset_prod
    deriv (∏ i ∈ u, f i ·) x = ∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • deriv (f i) x :=
  (HasDerivAt.fun_finset_prod fun i hi ↦ (hf i hi).hasDerivAt).deriv

theorem deriv_finset_prod (hf : ∀ i ∈ u, DifferentiableAt 𝕜 (f i) x) :
#print axioms deriv_finset_prod
    deriv (∏ i ∈ u, f i) x = ∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • deriv (f i) x :=
  (HasDerivAt.finset_prod fun i hi ↦ (hf i hi).hasDerivAt).deriv

theorem derivWithin_fun_finset_prod (hf : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (f i) s x) :
#print axioms derivWithin_fun_finset_prod
    derivWithin (∏ i ∈ u, f i ·) s x =
      ∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • derivWithin (f i) s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (HasDerivWithinAt.fun_finset_prod fun i hi ↦ (hf i hi).hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_finset_prod (hf : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (f i) s x) :
#print axioms derivWithin_finset_prod
    derivWithin (∏ i ∈ u, f i) s x =
      ∑ i ∈ u, (∏ j ∈ u.erase i, f j x) • derivWithin (f i) s x := by
  convert derivWithin_fun_finset_prod hf; simp

end HasDeriv

variable {ι : Type*} {𝔸' : Type*} [NormedCommRing 𝔸'] [NormedAlgebra 𝕜 𝔸']
  {u : Finset ι} {f : ι → 𝕜 → 𝔸'}

@[fun_prop]
theorem DifferentiableAt.fun_finset_prod (hd : ∀ i ∈ u, DifferentiableAt 𝕜 (f i) x) :
#print axioms DifferentiableAt.fun_finset_prod
    DifferentiableAt 𝕜 (∏ i ∈ u, f i ·) x := by
  classical
  exact
    (HasDerivAt.fun_finset_prod (fun i hi ↦ DifferentiableAt.hasDerivAt (hd i hi))).differentiableAt

@[fun_prop]
theorem DifferentiableAt.finset_prod (hd : ∀ i ∈ u, DifferentiableAt 𝕜 (f i) x) :
#print axioms DifferentiableAt.finset_prod
    DifferentiableAt 𝕜 (∏ i ∈ u, f i) x := by
  convert DifferentiableAt.fun_finset_prod hd; simp

@[fun_prop]
theorem DifferentiableWithinAt.fun_finset_prod (hd : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (f i) s x) :
#print axioms DifferentiableWithinAt.fun_finset_prod
    DifferentiableWithinAt 𝕜 (∏ i ∈ u, f i ·) s x := by
  classical
  exact (HasDerivWithinAt.fun_finset_prod (fun i hi ↦
    DifferentiableWithinAt.hasDerivWithinAt (hd i hi))).differentiableWithinAt

@[fun_prop]
theorem DifferentiableWithinAt.finset_prod (hd : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (f i) s x) :
#print axioms DifferentiableWithinAt.finset_prod
    DifferentiableWithinAt 𝕜 (∏ i ∈ u, f i) s x := by
  convert DifferentiableWithinAt.fun_finset_prod hd; simp

@[fun_prop]
theorem DifferentiableOn.fun_finset_prod (hd : ∀ i ∈ u, DifferentiableOn 𝕜 (f i) s) :
#print axioms DifferentiableOn.fun_finset_prod
    DifferentiableOn 𝕜 (∏ i ∈ u, f i ·) s :=
  fun x hx ↦ .fun_finset_prod (fun i hi ↦ hd i hi x hx)

@[fun_prop]
theorem DifferentiableOn.finset_prod (hd : ∀ i ∈ u, DifferentiableOn 𝕜 (f i) s) :
#print axioms DifferentiableOn.finset_prod
    DifferentiableOn 𝕜 (∏ i ∈ u, f i) s :=
  fun x hx ↦ .finset_prod (fun i hi ↦ hd i hi x hx)

@[fun_prop]
theorem Differentiable.fun_finset_prod (hd : ∀ i ∈ u, Differentiable 𝕜 (f i)) :
#print axioms Differentiable.fun_finset_prod
    Differentiable 𝕜 (∏ i ∈ u, f i ·) :=
  fun x ↦ .fun_finset_prod (fun i hi ↦ hd i hi x)

@[fun_prop]
theorem Differentiable.finset_prod (hd : ∀ i ∈ u, Differentiable 𝕜 (f i)) :
#print axioms Differentiable.finset_prod
    Differentiable 𝕜 (∏ i ∈ u, f i) :=
  fun x ↦ .finset_prod (fun i hi ↦ hd i hi x)

end Prod

section Div

variable {𝕜' : Type*} [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {c : 𝕜 → 𝕜'} {c' : 𝕜'}

theorem HasDerivAt.div_const (hc : HasDerivAt c c' x) (d : 𝕜') :
#print axioms HasDerivAt.div_const
    HasDerivAt (fun x => c x / d) (c' / d) x := by
  simpa only [div_eq_mul_inv] using hc.mul_const d⁻¹

theorem HasDerivWithinAt.div_const (hc : HasDerivWithinAt c c' s x) (d : 𝕜') :
#print axioms HasDerivWithinAt.div_const
    HasDerivWithinAt (fun x => c x / d) (c' / d) s x := by
  simpa only [div_eq_mul_inv] using hc.mul_const d⁻¹

theorem HasStrictDerivAt.div_const (hc : HasStrictDerivAt c c' x) (d : 𝕜') :
#print axioms HasStrictDerivAt.div_const
    HasStrictDerivAt (fun x => c x / d) (c' / d) x := by
  simpa only [div_eq_mul_inv] using hc.mul_const d⁻¹

@[fun_prop]
theorem DifferentiableWithinAt.div_const (hc : DifferentiableWithinAt 𝕜 c s x) (d : 𝕜') :
#print axioms DifferentiableWithinAt.div_const
    DifferentiableWithinAt 𝕜 (fun x => c x / d) s x :=
  (hc.hasDerivWithinAt.div_const _).differentiableWithinAt

@[simp, fun_prop]
theorem DifferentiableAt.div_const (hc : DifferentiableAt 𝕜 c x) (d : 𝕜') :
#print axioms DifferentiableAt.div_const
    DifferentiableAt 𝕜 (fun x => c x / d) x :=
  (hc.hasDerivAt.div_const _).differentiableAt

@[fun_prop]
theorem DifferentiableOn.div_const (hc : DifferentiableOn 𝕜 c s) (d : 𝕜') :
#print axioms DifferentiableOn.div_const
    DifferentiableOn 𝕜 (fun x => c x / d) s := fun x hx => (hc x hx).div_const d

@[simp, fun_prop]
theorem Differentiable.div_const (hc : Differentiable 𝕜 c) (d : 𝕜') :
#print axioms Differentiable.div_const
    Differentiable 𝕜 fun x => c x / d := fun x => (hc x).div_const d

theorem derivWithin_div_const (c : 𝕜 → 𝕜') (d : 𝕜') :
#print axioms derivWithin_div_const
    derivWithin (fun x => c x / d) s x = derivWithin c s x / d := by
  simp [div_eq_mul_inv, derivWithin_mul_const_field]

@[simp]
theorem deriv_div_const (d : 𝕜') : deriv (fun x => c x / d) x = deriv c x / d := by
#print axioms deriv_div_const
  simp only [div_eq_mul_inv, deriv_mul_const_field]

end Div

section CLMCompApply

/-! ### Derivative of the pointwise composition/application of continuous linear maps -/


open ContinuousLinearMap

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {c : 𝕜 → F →L[𝕜] G} {c' : F →L[𝕜] G}
  {d : 𝕜 → E →L[𝕜] F} {d' : E →L[𝕜] F} {u : 𝕜 → F} {u' : F}

theorem HasStrictDerivAt.clm_comp (hc : HasStrictDerivAt c c' x) (hd : HasStrictDerivAt d d' x) :
#print axioms HasStrictDerivAt.clm_comp
    HasStrictDerivAt (fun y => (c y).comp (d y)) (c'.comp (d x) + (c x).comp d') x := by
  simpa [add_comm] using (hc.hasStrictFDerivAt.clm_comp hd.hasStrictFDerivAt).hasStrictDerivAt

theorem HasDerivWithinAt.clm_comp (hc : HasDerivWithinAt c c' s x)
#print axioms HasDerivWithinAt.clm_comp
    (hd : HasDerivWithinAt d d' s x) :
    HasDerivWithinAt (fun y => (c y).comp (d y)) (c'.comp (d x) + (c x).comp d') s x := by
  simpa [add_comm] using (hc.hasFDerivWithinAt.clm_comp hd.hasFDerivWithinAt).hasDerivWithinAt

theorem HasDerivAt.clm_comp (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
#print axioms HasDerivAt.clm_comp
    HasDerivAt (fun y => (c y).comp (d y)) (c'.comp (d x) + (c x).comp d') x := by
  rw [← hasDerivWithinAt_univ] at *
  exact hc.clm_comp hd

theorem derivWithin_clm_comp (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_clm_comp
    (hd : DifferentiableWithinAt 𝕜 d s x) :
    derivWithin (fun y => (c y).comp (d y)) s x =
      (derivWithin c s x).comp (d x) + (c x).comp (derivWithin d s x) := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.clm_comp hd.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem deriv_clm_comp (hc : DifferentiableAt 𝕜 c x) (hd : DifferentiableAt 𝕜 d x) :
#print axioms deriv_clm_comp
    deriv (fun y => (c y).comp (d y)) x = (deriv c x).comp (d x) + (c x).comp (deriv d x) :=
  (hc.hasDerivAt.clm_comp hd.hasDerivAt).deriv

theorem HasStrictDerivAt.clm_apply (hc : HasStrictDerivAt c c' x) (hu : HasStrictDerivAt u u' x) :
#print axioms HasStrictDerivAt.clm_apply
    HasStrictDerivAt (fun y => (c y) (u y)) (c' (u x) + c x u') x := by
  simpa [add_comm] using (hc.hasStrictFDerivAt.clm_apply hu.hasStrictFDerivAt).hasStrictDerivAt

theorem HasDerivWithinAt.clm_apply (hc : HasDerivWithinAt c c' s x)
#print axioms HasDerivWithinAt.clm_apply
    (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun y => (c y) (u y)) (c' (u x) + c x u') s x := by
  simpa [add_comm] using (hc.hasFDerivWithinAt.clm_apply hu.hasFDerivWithinAt).hasDerivWithinAt

theorem HasDerivAt.clm_apply (hc : HasDerivAt c c' x) (hu : HasDerivAt u u' x) :
#print axioms HasDerivAt.clm_apply
    HasDerivAt (fun y => (c y) (u y)) (c' (u x) + c x u') x := by
  simpa [add_comm] using (hc.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt

theorem derivWithin_clm_apply (hc : DifferentiableWithinAt 𝕜 c s x)
#print axioms derivWithin_clm_apply
    (hu : DifferentiableWithinAt 𝕜 u s x) :
    derivWithin (fun y => (c y) (u y)) s x = derivWithin c s x (u x) + c x (derivWithin u s x) := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hc.hasDerivWithinAt.clm_apply hu.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem deriv_clm_apply (hc : DifferentiableAt 𝕜 c x) (hu : DifferentiableAt 𝕜 u x) :
#print axioms deriv_clm_apply
    deriv (fun y => (c y) (u y)) x = deriv c x (u x) + c x (deriv u x) :=
  (hc.hasDerivAt.clm_apply hu.hasDerivAt).deriv

end CLMCompApply

#print axioms hasDerivWithinAt_of_bilinear
#print axioms hasDerivAt_of_bilinear
#print axioms hasStrictDerivAt_of_bilinear
#print axioms derivWithin_of_bilinear
#print axioms deriv_of_bilinear
#print axioms HasDerivWithinAt.smul
#print axioms HasDerivAt.smul
#print axioms HasStrictDerivAt.smul
#print axioms derivWithin_fun_smul
#print axioms derivWithin_smul
#print axioms deriv_fun_smul
#print axioms deriv_smul
#print axioms HasStrictDerivAt.smul_const
#print axioms HasDerivWithinAt.smul_const
#print axioms HasDerivAt.smul_const
#print axioms derivWithin_smul_const
#print axioms deriv_smul_const
#print axioms HasStrictDerivAt.const_smul
#print axioms HasDerivAtFilter.const_smul
#print axioms HasDerivWithinAt.const_smul
#print axioms HasDerivAt.const_smul
#print axioms derivWithin_fun_const_smul
#print axioms derivWithin_const_smul
#print axioms derivWithin_fun_const_smul_field
#print axioms derivWithin_const_smul_field
#print axioms deriv_fun_const_smul
#print axioms deriv_const_smul
#print axioms deriv_fun_const_smul_field
#print axioms deriv_const_smul_field
#print axioms HasDerivWithinAt.mul
#print axioms HasDerivAt.mul
#print axioms HasStrictDerivAt.mul
#print axioms derivWithin_fun_mul
#print axioms derivWithin_mul
#print axioms deriv_fun_mul
#print axioms deriv_mul
#print axioms HasDerivWithinAt.mul_const
#print axioms HasDerivAt.mul_const
#print axioms hasDerivAt_mul_const
#print axioms HasStrictDerivAt.mul_const
#print axioms derivWithin_mul_const
#print axioms derivWithin_mul_const_field
#print axioms deriv_mul_const
#print axioms deriv_mul_const_field
#print axioms deriv_mul_const_field'
#print axioms HasDerivWithinAt.const_mul
#print axioms HasDerivAt.const_mul
#print axioms hasDerivAt_const_mul
#print axioms HasStrictDerivAt.const_mul
#print axioms derivWithin_const_mul
#print axioms derivWithin_const_mul_field
#print axioms deriv_const_mul
#print axioms deriv_const_mul_field
#print axioms deriv_const_mul_field'
#print axioms HasDerivAt.fun_finset_prod
#print axioms HasDerivAt.finset_prod
#print axioms HasDerivWithinAt.fun_finset_prod
#print axioms HasDerivWithinAt.finset_prod
#print axioms HasStrictDerivAt.fun_finset_prod
#print axioms HasStrictDerivAt.finset_prod
#print axioms deriv_fun_finset_prod
#print axioms deriv_finset_prod
#print axioms derivWithin_fun_finset_prod
#print axioms derivWithin_finset_prod
#print axioms DifferentiableAt.fun_finset_prod
#print axioms DifferentiableAt.finset_prod
#print axioms DifferentiableWithinAt.fun_finset_prod
#print axioms DifferentiableWithinAt.finset_prod
#print axioms DifferentiableOn.fun_finset_prod
#print axioms DifferentiableOn.finset_prod
#print axioms Differentiable.fun_finset_prod
#print axioms Differentiable.finset_prod
#print axioms HasDerivAt.div_const
#print axioms HasDerivWithinAt.div_const
#print axioms HasStrictDerivAt.div_const
#print axioms DifferentiableWithinAt.div_const
#print axioms DifferentiableAt.div_const
#print axioms DifferentiableOn.div_const
#print axioms Differentiable.div_const
#print axioms derivWithin_div_const
#print axioms deriv_div_const
#print axioms HasStrictDerivAt.clm_comp
#print axioms HasDerivWithinAt.clm_comp
#print axioms HasDerivAt.clm_comp
#print axioms derivWithin_clm_comp
#print axioms deriv_clm_comp
#print axioms HasStrictDerivAt.clm_apply
#print axioms HasDerivWithinAt.clm_apply
#print axioms HasDerivAt.clm_apply
#print axioms derivWithin_clm_apply
#print axioms deriv_clm_apply

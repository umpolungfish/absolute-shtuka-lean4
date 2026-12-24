/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Eric Wieser
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Algebra

/-!
# Quaternions as a normed algebra

In this file we define the following structures on the space `ℍ := ℍ[ℝ]` of quaternions:

* inner product space;
* normed ring;
* normed space over `ℝ`.

We show that the norm on `ℍ[ℝ]` agrees with the Euclidean norm of its components.

## Notation

The following notation is available with `open Quaternion` or `open scoped Quaternion`:

* `ℍ` : quaternions

## Tags

quaternion, normed ring, normed space, normed algebra
-/

@[expose] public section


@[inherit_doc] scoped[Quaternion] notation "ℍ" => Quaternion ℝ

open scoped RealInnerProductSpace

namespace Quaternion

instance : Inner ℝ ℍ :=
  ⟨fun a b => (a * star b).re⟩

theorem inner_self (a : ℍ) : ⟪a, a⟫ = normSq a :=
#print axioms inner_self
  rfl

theorem inner_def (a b : ℍ) : ⟪a, b⟫ = (a * star b).re :=
#print axioms inner_def
  rfl

noncomputable instance : NormedAddCommGroup ℍ :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ ℍ _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun x y => by simp [inner_def, mul_comm]
      re_inner_nonneg := fun _ => normSq_nonneg
      definite := fun _ => normSq_eq_zero.1
      add_left := fun x y z => by simp only [inner_def, add_mul, re_add]
      smul_left := fun x y r => by simp [inner_def] }

noncomputable instance : InnerProductSpace ℝ ℍ :=
  InnerProductSpace.ofCore _

theorem normSq_eq_norm_mul_self (a : ℍ) : normSq a = ‖a‖ * ‖a‖ := by
#print axioms normSq_eq_norm_mul_self
  rw [← inner_self, real_inner_self_eq_norm_mul_norm]

instance : NormOneClass ℍ :=
  ⟨by rw [norm_eq_sqrt_real_inner, inner_self, normSq.map_one, Real.sqrt_one]⟩

@[simp, norm_cast]
theorem norm_coe (a : ℝ) : ‖(a : ℍ)‖ = ‖a‖ := by
#print axioms norm_coe
  rw [norm_eq_sqrt_real_inner, inner_self, normSq_coe, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

@[simp, norm_cast]
theorem nnnorm_coe (a : ℝ) : ‖(a : ℍ)‖₊ = ‖a‖₊ :=
#print axioms nnnorm_coe
  Subtype.ext <| norm_coe a

-- This does not need to be `@[simp]`, as it is a consequence of later simp lemmas.
theorem norm_star (a : ℍ) : ‖star a‖ = ‖a‖ := by
#print axioms norm_star
  simp_rw [norm_eq_sqrt_real_inner, inner_self, normSq_star]

-- This does not need to be `@[simp]`, as it is a consequence of later simp lemmas.
theorem nnnorm_star (a : ℍ) : ‖star a‖₊ = ‖a‖₊ :=
#print axioms nnnorm_star
  Subtype.ext <| norm_star a

noncomputable instance : NormedDivisionRing ℍ where
  dist_eq _ _ := rfl
  norm_mul _ _ := by simp_rw [norm_eq_sqrt_real_inner, inner_self]; simp

noncomputable instance : NormedAlgebra ℝ ℍ where
  norm_smul_le := norm_smul_le
  toAlgebra := Quaternion.algebra

instance : CStarRing ℍ where
  norm_mul_self_le x :=
    le_of_eq <| Eq.symm <| (norm_mul _ _).trans <| congr_arg (· * ‖x‖) (norm_star x)

/-- Coercion from `ℂ` to `ℍ`. -/
@[coe] def coeComplex (z : ℂ) : ℍ := ⟨z.re, z.im, 0, 0⟩

instance : Coe ℂ ℍ := ⟨coeComplex⟩

@[simp, norm_cast]
theorem re_coeComplex (z : ℂ) : (z : ℍ).re = z.re :=
#print axioms re_coeComplex
  rfl

@[deprecated (since := "2025-08-31")] alias coeComplex_re := re_coeComplex

@[simp, norm_cast]
theorem imI_coeComplex (z : ℂ) : (z : ℍ).imI = z.im :=
#print axioms imI_coeComplex
  rfl

@[deprecated (since := "2025-08-31")] alias coeComplex_imI := imI_coeComplex

@[simp, norm_cast]
theorem imJ_coeComplex (z : ℂ) : (z : ℍ).imJ = 0 :=
#print axioms imJ_coeComplex
  rfl

@[deprecated (since := "2025-08-31")] alias coeComplex_imJ := imJ_coeComplex

@[simp, norm_cast]
theorem imK_coeComplex (z : ℂ) : (z : ℍ).imK = 0 :=
#print axioms imK_coeComplex
  rfl

@[deprecated (since := "2025-08-31")] alias coeComplex_imK := imK_coeComplex

@[simp, norm_cast]
theorem coeComplex_add (z w : ℂ) : ↑(z + w) = (z + w : ℍ) := by ext <;> simp
#print axioms coeComplex_add

@[simp, norm_cast]
theorem coeComplex_mul (z w : ℂ) : ↑(z * w) = (z * w : ℍ) := by ext <;> simp
#print axioms coeComplex_mul

@[simp, norm_cast]
theorem coeComplex_zero : ((0 : ℂ) : ℍ) = 0 :=
#print axioms coeComplex_zero
  rfl

@[simp, norm_cast]
theorem coeComplex_one : ((1 : ℂ) : ℍ) = 1 :=
#print axioms coeComplex_one
  rfl

@[simp, norm_cast]
theorem coe_real_complex_mul (r : ℝ) (z : ℂ) : (r • z : ℍ) = ↑r * ↑z := by ext <;> simp
#print axioms coe_real_complex_mul

@[simp, norm_cast]
theorem coeComplex_coe (r : ℝ) : ((r : ℂ) : ℍ) = r :=
#print axioms coeComplex_coe
  rfl

/-- Coercion `ℂ →ₐ[ℝ] ℍ` as an algebra homomorphism. -/
def ofComplex : ℂ →ₐ[ℝ] ℍ where
  toFun := (↑)
  map_one' := rfl
  map_zero' := rfl
  map_add' := coeComplex_add
  map_mul' := coeComplex_mul
  commutes' _ := rfl

@[simp]
theorem coe_ofComplex : ⇑ofComplex = coeComplex := rfl
#print axioms coe_ofComplex

/-- The norm of the components as a Euclidean vector equals the norm of the quaternion. -/
lemma norm_toLp_equivTuple (x : ℍ) : ‖WithLp.toLp 2 (equivTuple ℝ x)‖ = ‖x‖ := by
#print axioms norm_toLp_equivTuple
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_self, normSq_def', PiLp.inner_apply,
    Fin.sum_univ_four]
  simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
  rfl

/-- `QuaternionAlgebra.linearEquivTuple` as a `LinearIsometryEquiv`. -/
@[simps apply symm_apply]
noncomputable def linearIsometryEquivTuple : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) (0 : ℝ) (-1 : ℝ)).trans
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm with
    toFun := fun a => !₂[a.1, a.2, a.3, a.4]
    invFun := fun a => ⟨a 0, a 1, a 2, a 3⟩
    norm_map' := norm_toLp_equivTuple }

@[continuity]
theorem continuous_coe : Continuous (coe : ℝ → ℍ) :=
#print axioms continuous_coe
  continuous_algebraMap ℝ ℍ

@[continuity]
theorem continuous_normSq : Continuous (normSq : ℍ → ℝ) := by
#print axioms continuous_normSq
  simpa [← normSq_eq_norm_mul_self] using
    (continuous_norm.fun_mul continuous_norm : Continuous fun q : ℍ => ‖q‖ * ‖q‖)

@[continuity]
theorem continuous_re : Continuous fun q : ℍ => q.re :=
#print axioms continuous_re
  (PiLp.continuous_apply 2 _ 0).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imI : Continuous fun q : ℍ => q.imI :=
#print axioms continuous_imI
  (PiLp.continuous_apply 2 _ 1).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imJ : Continuous fun q : ℍ => q.imJ :=
#print axioms continuous_imJ
  (PiLp.continuous_apply 2 _ 2).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imK : Continuous fun q : ℍ => q.imK :=
#print axioms continuous_imK
  (PiLp.continuous_apply 2 _ 3).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_im : Continuous fun q : ℍ => q.im := by
#print axioms continuous_im
  simpa only [← sub_re_self] using continuous_id.sub (continuous_coe.comp continuous_re)

instance : CompleteSpace ℍ :=
  haveI : IsUniformEmbedding linearIsometryEquivTuple.toLinearEquiv.toEquiv.symm :=
    linearIsometryEquivTuple.toContinuousLinearEquiv.symm.isUniformEmbedding
  (completeSpace_congr this).1 inferInstance

section infinite_sum

variable {α : Type*} {L : SummationFilter α}

@[simp, norm_cast]
theorem hasSum_coe {f : α → ℝ} {r : ℝ} : HasSum (fun a => (f a : ℍ)) (↑r : ℍ) L ↔ HasSum f r L :=
#print axioms hasSum_coe
  ⟨fun h => by
    simpa only using
    h.map (show ℍ →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _) continuous_re,
    fun h => by simpa only using h.map (algebraMap ℝ ℍ) (continuous_algebraMap _ _)⟩

@[simp, norm_cast]
theorem summable_coe {f : α → ℝ} : (Summable (fun a => (f a : ℍ)) L) ↔ Summable f L := by
#print axioms summable_coe
  simpa only using
    Summable.map_iff_of_leftInverse (algebraMap ℝ ℍ) (show ℍ →ₗ[ℝ] ℝ from
      QuaternionAlgebra.reₗ _ _ _)
      (continuous_algebraMap _ _) continuous_re re_coe

@[norm_cast]
theorem tsum_coe (f : α → ℝ) : (∑'[L] a, (f a : ℍ)) = ↑(∑'[L] a, f a) :=
#print axioms tsum_coe
  (Function.LeftInverse.map_tsum f (continuous_algebraMap _ _) continuous_re re_coe).symm

end infinite_sum

end Quaternion

#print axioms inner_self
#print axioms inner_def
#print axioms normSq_eq_norm_mul_self
#print axioms norm_coe
#print axioms nnnorm_coe
#print axioms norm_star
#print axioms nnnorm_star
#print axioms re_coeComplex
#print axioms imI_coeComplex
#print axioms imJ_coeComplex
#print axioms imK_coeComplex
#print axioms coeComplex_add
#print axioms coeComplex_mul
#print axioms coeComplex_zero
#print axioms coeComplex_one
#print axioms coe_real_complex_mul
#print axioms coeComplex_coe
#print axioms ofComplex
#print axioms coe_ofComplex
#print axioms norm_toLp_equivTuple
#print axioms linearIsometryEquivTuple
#print axioms continuous_coe
#print axioms continuous_normSq
#print axioms continuous_re
#print axioms continuous_imI
#print axioms continuous_imJ
#print axioms continuous_imK
#print axioms continuous_im
#print axioms hasSum_coe
#print axioms summable_coe
#print axioms tsum_coe

/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-!
# Closure, interior, and frontier of preimages under `re` and `im`

In this fact we use the fact that `ℂ` is naturally homeomorphic to `ℝ × ℝ` to deduce some
topological properties of `Complex.re` and `Complex.im`.

## Main statements

Each statement about `Complex.re` listed below has a counterpart about `Complex.im`.

* `Complex.isHomeomorphicTrivialFiberBundle_re`: `Complex.re` turns `ℂ` into a trivial
  topological fiber bundle over `ℝ`;
* `Complex.isOpenMap_re`, `Complex.isQuotientMap_re`: in particular, `Complex.re` is an open map
  and is a quotient map;
* `Complex.interior_preimage_re`, `Complex.closure_preimage_re`, `Complex.frontier_preimage_re`:
  formulas for `interior (Complex.re ⁻¹' s)` etc;
* `Complex.interior_setOf_re_le` etc: particular cases of the above formulas in the cases when `s`
  is one of the infinite intervals `Set.Ioi a`, `Set.Ici a`, `Set.Iio a`, and `Set.Iic a`,
  formulated as `interior {z : ℂ | z.re ≤ a} = {z | z.re < a}` etc.

## Tags

complex, real part, imaginary part, closure, interior, frontier
-/

public section

open Set Topology

noncomputable section

namespace Complex

/-- `Complex.re` turns `ℂ` into a trivial topological fiber bundle over `ℝ`. -/
theorem isHomeomorphicTrivialFiberBundle_re : IsHomeomorphicTrivialFiberBundle ℝ re :=
#print axioms isHomeomorphicTrivialFiberBundle_re
  ⟨equivRealProdCLM.toHomeomorph, fun _ => rfl⟩

/-- `Complex.im` turns `ℂ` into a trivial topological fiber bundle over `ℝ`. -/
theorem isHomeomorphicTrivialFiberBundle_im : IsHomeomorphicTrivialFiberBundle ℝ im :=
#print axioms isHomeomorphicTrivialFiberBundle_im
  ⟨equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ), fun _ => rfl⟩

theorem isOpenMap_re : IsOpenMap re :=
#print axioms isOpenMap_re
  isHomeomorphicTrivialFiberBundle_re.isOpenMap_proj

theorem isOpenMap_im : IsOpenMap im :=
#print axioms isOpenMap_im
  isHomeomorphicTrivialFiberBundle_im.isOpenMap_proj

theorem isQuotientMap_re : IsQuotientMap re :=
#print axioms isQuotientMap_re
  isHomeomorphicTrivialFiberBundle_re.isQuotientMap_proj

theorem isQuotientMap_im : IsQuotientMap im :=
#print axioms isQuotientMap_im
  isHomeomorphicTrivialFiberBundle_im.isQuotientMap_proj

theorem interior_preimage_re (s : Set ℝ) : interior (re ⁻¹' s) = re ⁻¹' interior s :=
#print axioms interior_preimage_re
  (isOpenMap_re.preimage_interior_eq_interior_preimage continuous_re _).symm

theorem interior_preimage_im (s : Set ℝ) : interior (im ⁻¹' s) = im ⁻¹' interior s :=
#print axioms interior_preimage_im
  (isOpenMap_im.preimage_interior_eq_interior_preimage continuous_im _).symm

theorem closure_preimage_re (s : Set ℝ) : closure (re ⁻¹' s) = re ⁻¹' closure s :=
#print axioms closure_preimage_re
  (isOpenMap_re.preimage_closure_eq_closure_preimage continuous_re _).symm

theorem closure_preimage_im (s : Set ℝ) : closure (im ⁻¹' s) = im ⁻¹' closure s :=
#print axioms closure_preimage_im
  (isOpenMap_im.preimage_closure_eq_closure_preimage continuous_im _).symm

theorem frontier_preimage_re (s : Set ℝ) : frontier (re ⁻¹' s) = re ⁻¹' frontier s :=
#print axioms frontier_preimage_re
  (isOpenMap_re.preimage_frontier_eq_frontier_preimage continuous_re _).symm

theorem frontier_preimage_im (s : Set ℝ) : frontier (im ⁻¹' s) = im ⁻¹' frontier s :=
#print axioms frontier_preimage_im
  (isOpenMap_im.preimage_frontier_eq_frontier_preimage continuous_im _).symm

@[simp]
theorem interior_setOf_re_le (a : ℝ) : interior { z : ℂ | z.re ≤ a } = { z | z.re < a } := by
#print axioms interior_setOf_re_le
  simpa only [interior_Iic] using interior_preimage_re (Iic a)

@[simp]
theorem interior_setOf_im_le (a : ℝ) : interior { z : ℂ | z.im ≤ a } = { z | z.im < a } := by
#print axioms interior_setOf_im_le
  simpa only [interior_Iic] using interior_preimage_im (Iic a)

@[simp]
theorem interior_setOf_le_re (a : ℝ) : interior { z : ℂ | a ≤ z.re } = { z | a < z.re } := by
#print axioms interior_setOf_le_re
  simpa only [interior_Ici] using interior_preimage_re (Ici a)

@[simp]
theorem interior_setOf_le_im (a : ℝ) : interior { z : ℂ | a ≤ z.im } = { z | a < z.im } := by
#print axioms interior_setOf_le_im
  simpa only [interior_Ici] using interior_preimage_im (Ici a)

@[simp]
theorem closure_setOf_re_lt (a : ℝ) : closure { z : ℂ | z.re < a } = { z | z.re ≤ a } := by
#print axioms closure_setOf_re_lt
  simpa only [closure_Iio] using closure_preimage_re (Iio a)

@[simp]
theorem closure_setOf_im_lt (a : ℝ) : closure { z : ℂ | z.im < a } = { z | z.im ≤ a } := by
#print axioms closure_setOf_im_lt
  simpa only [closure_Iio] using closure_preimage_im (Iio a)

@[simp]
theorem closure_setOf_lt_re (a : ℝ) : closure { z : ℂ | a < z.re } = { z | a ≤ z.re } := by
#print axioms closure_setOf_lt_re
  simpa only [closure_Ioi] using closure_preimage_re (Ioi a)

@[simp]
theorem closure_setOf_lt_im (a : ℝ) : closure { z : ℂ | a < z.im } = { z | a ≤ z.im } := by
#print axioms closure_setOf_lt_im
  simpa only [closure_Ioi] using closure_preimage_im (Ioi a)

@[simp]
theorem frontier_setOf_re_le (a : ℝ) : frontier { z : ℂ | z.re ≤ a } = { z | z.re = a } := by
#print axioms frontier_setOf_re_le
  simpa only [frontier_Iic] using frontier_preimage_re (Iic a)

@[simp]
theorem frontier_setOf_im_le (a : ℝ) : frontier { z : ℂ | z.im ≤ a } = { z | z.im = a } := by
#print axioms frontier_setOf_im_le
  simpa only [frontier_Iic] using frontier_preimage_im (Iic a)

@[simp]
theorem frontier_setOf_le_re (a : ℝ) : frontier { z : ℂ | a ≤ z.re } = { z | z.re = a } := by
#print axioms frontier_setOf_le_re
  simpa only [frontier_Ici] using frontier_preimage_re (Ici a)

@[simp]
theorem frontier_setOf_le_im (a : ℝ) : frontier { z : ℂ | a ≤ z.im } = { z | z.im = a } := by
#print axioms frontier_setOf_le_im
  simpa only [frontier_Ici] using frontier_preimage_im (Ici a)

@[simp]
theorem frontier_setOf_re_lt (a : ℝ) : frontier { z : ℂ | z.re < a } = { z | z.re = a } := by
#print axioms frontier_setOf_re_lt
  simpa only [frontier_Iio] using frontier_preimage_re (Iio a)

@[simp]
theorem frontier_setOf_im_lt (a : ℝ) : frontier { z : ℂ | z.im < a } = { z | z.im = a } := by
#print axioms frontier_setOf_im_lt
  simpa only [frontier_Iio] using frontier_preimage_im (Iio a)

@[simp]
theorem frontier_setOf_lt_re (a : ℝ) : frontier { z : ℂ | a < z.re } = { z | z.re = a } := by
#print axioms frontier_setOf_lt_re
  simpa only [frontier_Ioi] using frontier_preimage_re (Ioi a)

@[simp]
theorem frontier_setOf_lt_im (a : ℝ) : frontier { z : ℂ | a < z.im } = { z | z.im = a } := by
#print axioms frontier_setOf_lt_im
  simpa only [frontier_Ioi] using frontier_preimage_im (Ioi a)

theorem closure_reProdIm (s t : Set ℝ) : closure (s ×ℂ t) = closure s ×ℂ closure t := by
#print axioms closure_reProdIm
  simpa only [← preimage_eq_preimage equivRealProdCLM.symm.toHomeomorph.surjective,
    equivRealProdCLM.symm.toHomeomorph.preimage_closure] using @closure_prod_eq _ _ _ _ s t

theorem interior_reProdIm (s t : Set ℝ) : interior (s ×ℂ t) = interior s ×ℂ interior t := by
#print axioms interior_reProdIm
  rw [reProdIm, reProdIm, interior_inter, interior_preimage_re, interior_preimage_im]

theorem frontier_reProdIm (s t : Set ℝ) :
#print axioms frontier_reProdIm
    frontier (s ×ℂ t) = closure s ×ℂ frontier t ∪ frontier s ×ℂ closure t := by
  simpa only [← preimage_eq_preimage equivRealProdCLM.symm.toHomeomorph.surjective,
    equivRealProdCLM.symm.toHomeomorph.preimage_frontier] using frontier_prod_eq s t

theorem frontier_setOf_le_re_and_le_im (a b : ℝ) :
#print axioms frontier_setOf_le_re_and_le_im
    frontier { z | a ≤ re z ∧ b ≤ im z } = { z | a ≤ re z ∧ im z = b ∨ re z = a ∧ b ≤ im z } := by
  simpa only [closure_Ici, frontier_Ici] using frontier_reProdIm (Ici a) (Ici b)

theorem frontier_setOf_le_re_and_im_le (a b : ℝ) :
#print axioms frontier_setOf_le_re_and_im_le
    frontier { z | a ≤ re z ∧ im z ≤ b } = { z | a ≤ re z ∧ im z = b ∨ re z = a ∧ im z ≤ b } := by
  simpa only [closure_Ici, closure_Iic, frontier_Ici, frontier_Iic] using
    frontier_reProdIm (Ici a) (Iic b)

end Complex

open Complex Metric

variable {s t : Set ℝ}

theorem IsOpen.reProdIm (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ×ℂ t) :=
#print axioms IsOpen.reProdIm
  (hs.preimage continuous_re).inter (ht.preimage continuous_im)

theorem IsClosed.reProdIm (hs : IsClosed s) (ht : IsClosed t) : IsClosed (s ×ℂ t) :=
#print axioms IsClosed.reProdIm
  (hs.preimage continuous_re).inter (ht.preimage continuous_im)

theorem Bornology.IsBounded.reProdIm (hs : IsBounded s) (ht : IsBounded t) : IsBounded (s ×ℂ t) :=
#print axioms Bornology.IsBounded.reProdIm
  antilipschitz_equivRealProd.isBounded_preimage (hs.prod ht)

section continuity

variable {α ι : Type*}

protected lemma TendstoUniformlyOn.re {f : ι → α → ℂ} {p : Filter ι} {g : α → ℂ} {K : Set α}
#print axioms TendstoUniformlyOn.re
    (hf : TendstoUniformlyOn f g p K) :
    TendstoUniformlyOn (fun n x => (f n x).re) (fun y => (g y).re) p K := by
  apply UniformContinuous.comp_tendstoUniformlyOn uniformContinuous_re hf

protected lemma TendstoUniformly.re {f : ι → α → ℂ} {p : Filter ι} {g : α → ℂ}
#print axioms TendstoUniformly.re
    (hf : TendstoUniformly f g p) :
    TendstoUniformly (fun n x => (f n x).re) (fun y => (g y).re) p := by
  apply UniformContinuous.comp_tendstoUniformly uniformContinuous_re hf

protected lemma TendstoUniformlyOn.im {f : ι → α → ℂ} {p : Filter ι} {g : α → ℂ} {K : Set α}
#print axioms TendstoUniformlyOn.im
    (hf : TendstoUniformlyOn f g p K) :
    TendstoUniformlyOn (fun n x => (f n x).im) (fun y => (g y).im) p K := by
  apply UniformContinuous.comp_tendstoUniformlyOn uniformContinuous_im hf

protected lemma TendstoUniformly.im {f : ι → α → ℂ} {p : Filter ι} {g : α → ℂ}
#print axioms TendstoUniformly.im
    (hf : TendstoUniformly f g p) :
    TendstoUniformly (fun n x => (f n x).im) (fun y => (g y).im) p := by
  apply UniformContinuous.comp_tendstoUniformly uniformContinuous_im hf

end continuity

#print axioms isHomeomorphicTrivialFiberBundle_re
#print axioms isHomeomorphicTrivialFiberBundle_im
#print axioms isOpenMap_re
#print axioms isOpenMap_im
#print axioms isQuotientMap_re
#print axioms isQuotientMap_im
#print axioms interior_preimage_re
#print axioms interior_preimage_im
#print axioms closure_preimage_re
#print axioms closure_preimage_im
#print axioms frontier_preimage_re
#print axioms frontier_preimage_im
#print axioms interior_setOf_re_le
#print axioms interior_setOf_im_le
#print axioms interior_setOf_le_re
#print axioms interior_setOf_le_im
#print axioms closure_setOf_re_lt
#print axioms closure_setOf_im_lt
#print axioms closure_setOf_lt_re
#print axioms closure_setOf_lt_im
#print axioms frontier_setOf_re_le
#print axioms frontier_setOf_im_le
#print axioms frontier_setOf_le_re
#print axioms frontier_setOf_le_im
#print axioms frontier_setOf_re_lt
#print axioms frontier_setOf_im_lt
#print axioms frontier_setOf_lt_re
#print axioms frontier_setOf_lt_im
#print axioms closure_reProdIm
#print axioms interior_reProdIm
#print axioms frontier_reProdIm
#print axioms frontier_setOf_le_re_and_le_im
#print axioms frontier_setOf_le_re_and_im_le
#print axioms IsOpen.reProdIm
#print axioms IsClosed.reProdIm
#print axioms Bornology.IsBounded.reProdIm
#print axioms TendstoUniformlyOn.re
#print axioms TendstoUniformly.re
#print axioms TendstoUniformlyOn.im
#print axioms TendstoUniformly.im

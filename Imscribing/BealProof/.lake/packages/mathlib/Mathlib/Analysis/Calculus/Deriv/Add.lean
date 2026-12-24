/-
Copyright (c) 2019 Gabriel Ebner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Sébastien Gouëzel, Yury Kudryashov, Anatole Dedecker
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# One-dimensional derivatives of sums etc

In this file we prove formulas about derivatives of `f + g`, `-f`, `f - g`, and `∑ i, f i x` for
functions from the base field to a normed space over this field.

For a more detailed overview of one-dimensional derivatives in mathlib, see the module docstring of
`Analysis/Calculus/Deriv/Basic`.

## Keywords

derivative
-/

public section

universe u v w

open scoped Topology Filter ENNReal

open Asymptotics Set

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {f g : 𝕜 → F}
variable {f' g' : F}
variable {x : 𝕜} {s : Set 𝕜} {L : Filter 𝕜}

section Add

/-! ### Derivative of the sum of two functions -/

@[to_fun]
nonrec theorem HasDerivAtFilter.add (hf : HasDerivAtFilter f f' x L)
    (hg : HasDerivAtFilter g g' x L) : HasDerivAtFilter (f + g) (f' + g') x L := by
  simpa using (hf.add hg).hasDerivAtFilter

@[to_fun]
nonrec theorem HasStrictDerivAt.add (hf : HasStrictDerivAt f f' x) (hg : HasStrictDerivAt g g' x) :
    HasStrictDerivAt (f + g) (f' + g') x := by simpa using (hf.add hg).hasStrictDerivAt

@[to_fun]
nonrec theorem HasDerivWithinAt.add (hf : HasDerivWithinAt f f' s x)
    (hg : HasDerivWithinAt g g' s x) : HasDerivWithinAt (f + g) (f' + g') s x :=
  hf.add hg

@[to_fun]
nonrec theorem HasDerivAt.add (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (f + g) (f' + g') x :=
  hf.add hg

theorem derivWithin_fun_add (hf : DifferentiableWithinAt 𝕜 f s x)
#print axioms derivWithin_fun_add
    (hg : DifferentiableWithinAt 𝕜 g s x) :
    derivWithin (fun y ↦ f y + g y) s x = derivWithin f s x + derivWithin g s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (hf.hasDerivWithinAt.add hg.hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_add (hf : DifferentiableWithinAt 𝕜 f s x)
#print axioms derivWithin_add
    (hg : DifferentiableWithinAt 𝕜 g s x) :
    derivWithin (f + g) s x = derivWithin f s x + derivWithin g s x :=
  derivWithin_fun_add hf hg

@[simp]
theorem deriv_fun_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
#print axioms deriv_fun_add
    deriv (fun y ↦ f y + g y) x = deriv f x + deriv g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

@[simp]
theorem deriv_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
#print axioms deriv_add
    deriv (f + g) x = deriv f x + deriv g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

@[simp]
theorem hasDerivAtFilter_add_const_iff (c : F) :
#print axioms hasDerivAtFilter_add_const_iff
    HasDerivAtFilter (f · + c) f' x L ↔ HasDerivAtFilter f f' x L :=
  hasFDerivAtFilter_add_const_iff c

alias ⟨_, HasDerivAtFilter.add_const⟩ := hasDerivAtFilter_add_const_iff

@[simp]
theorem hasStrictDerivAt_add_const_iff (c : F) :
#print axioms hasStrictDerivAt_add_const_iff
    HasStrictDerivAt (f · + c) f' x ↔ HasStrictDerivAt f f' x :=
  hasStrictFDerivAt_add_const_iff c

alias ⟨_, HasStrictDerivAt.add_const⟩ := hasStrictDerivAt_add_const_iff

@[simp]
theorem hasDerivWithinAt_add_const_iff (c : F) :
#print axioms hasDerivWithinAt_add_const_iff
    HasDerivWithinAt (f · + c) f' s x ↔ HasDerivWithinAt f f' s x :=
  hasDerivAtFilter_add_const_iff c

alias ⟨_, HasDerivWithinAt.add_const⟩ := hasDerivWithinAt_add_const_iff

@[simp]
theorem hasDerivAt_add_const_iff (c : F) : HasDerivAt (f · + c) f' x ↔ HasDerivAt f f' x :=
#print axioms hasDerivAt_add_const_iff
  hasDerivAtFilter_add_const_iff c

alias ⟨_, HasDerivAt.add_const⟩ := hasDerivAt_add_const_iff

theorem derivWithin_add_const (c : F) :
#print axioms derivWithin_add_const
    derivWithin (fun y ↦ f y + c) s x = derivWithin f s x := by
  simp only [derivWithin, fderivWithin_add_const]

theorem deriv_add_const (c : F) : deriv (fun y ↦ f y + c) x = deriv f x := by
#print axioms deriv_add_const
  simp only [deriv, fderiv_add_const]

@[simp]
theorem deriv_add_const' (c : F) : (deriv fun y ↦ f y + c) = deriv f :=
#print axioms deriv_add_const
  funext fun _ ↦ deriv_add_const c

theorem hasDerivAtFilter_const_add_iff (c : F) :
#print axioms hasDerivAtFilter_const_add_iff
    HasDerivAtFilter (c + f ·) f' x L ↔ HasDerivAtFilter f f' x L :=
  hasFDerivAtFilter_const_add_iff c

alias ⟨_, HasDerivAtFilter.const_add⟩ := hasDerivAtFilter_const_add_iff

@[simp]
theorem hasStrictDerivAt_const_add_iff (c : F) :
#print axioms hasStrictDerivAt_const_add_iff
    HasStrictDerivAt (c + f ·) f' x ↔ HasStrictDerivAt f f' x :=
  hasStrictFDerivAt_const_add_iff c

alias ⟨_, HasStrictDerivAt.const_add⟩ := hasStrictDerivAt_const_add_iff

@[simp]
theorem hasDerivWithinAt_const_add_iff (c : F) :
#print axioms hasDerivWithinAt_const_add_iff
    HasDerivWithinAt (c + f ·) f' s x ↔ HasDerivWithinAt f f' s x :=
  hasDerivAtFilter_const_add_iff c

alias ⟨_, HasDerivWithinAt.const_add⟩ := hasDerivWithinAt_const_add_iff

@[simp]
theorem hasDerivAt_const_add_iff (c : F) : HasDerivAt (c + f ·) f' x ↔ HasDerivAt f f' x :=
#print axioms hasDerivAt_const_add_iff
  hasDerivAtFilter_const_add_iff c

alias ⟨_, HasDerivAt.const_add⟩ := hasDerivAt_const_add_iff

theorem derivWithin_const_add (c : F) :
#print axioms derivWithin_const_add
    derivWithin (c + f ·) s x = derivWithin f s x := by
  simp only [derivWithin, fderivWithin_const_add]

@[simp]
theorem derivWithin_const_add_fun (c : F) :
#print axioms derivWithin_const_add_fun
    derivWithin (c + f ·) = derivWithin f := by
  ext
  apply derivWithin_const_add

theorem deriv_const_add (c : F) : deriv (c + f ·) x = deriv f x := by
#print axioms deriv_const_add
  simp only [deriv, fderiv_const_add]

@[simp]
theorem deriv_const_add' (c : F) : (deriv (c + f ·)) = deriv f :=
#print axioms deriv_const_add
  funext fun _ ↦ deriv_const_add c

@[deprecated (since := "2025-10-06")]
alias differentiableAt_comp_const_add := differentiableAt_comp_add_left

lemma differentiableAt_comp_add_const {a b : 𝕜} :
#print axioms differentiableAt_comp_add_const
    DifferentiableAt 𝕜 (fun x ↦ f (x + b)) a ↔ DifferentiableAt 𝕜 f (a + b) := by
  grind [add_comm, differentiableAt_comp_add_left]

lemma differentiableAt_iff_comp_const_add {a b : 𝕜} :
#print axioms differentiableAt_iff_comp_const_add
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ f (b + x)) (-b + a) := by
  simp [differentiableAt_comp_add_left]

lemma differentiableAt_iff_comp_add_const {a b : 𝕜} :
#print axioms differentiableAt_iff_comp_add_const
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ f (x + b)) (a - b) := by
  simp [differentiableAt_comp_add_const]

end Add

section Sum

/-! ### Derivative of a finite sum of functions -/

variable {ι : Type*} {u : Finset ι} {A : ι → 𝕜 → F} {A' : ι → F}

theorem HasDerivAtFilter.fun_sum (h : ∀ i ∈ u, HasDerivAtFilter (A i) (A' i) x L) :
#print axioms HasDerivAtFilter.fun_sum
    HasDerivAtFilter (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x L := by
  simpa using (HasFDerivAtFilter.fun_sum h).hasDerivAtFilter

theorem HasDerivAtFilter.sum (h : ∀ i ∈ u, HasDerivAtFilter (A i) (A' i) x L) :
#print axioms HasDerivAtFilter.sum
    HasDerivAtFilter (∑ i ∈ u, A i) (∑ i ∈ u, A' i) x L := by
  convert HasDerivAtFilter.fun_sum h
  simp

theorem HasStrictDerivAt.fun_sum (h : ∀ i ∈ u, HasStrictDerivAt (A i) (A' i) x) :
#print axioms HasStrictDerivAt.fun_sum
    HasStrictDerivAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x := by
  simpa using (HasStrictFDerivAt.fun_sum h).hasStrictDerivAt

theorem HasStrictDerivAt.sum (h : ∀ i ∈ u, HasStrictDerivAt (A i) (A' i) x) :
#print axioms HasStrictDerivAt.sum
    HasStrictDerivAt (∑ i ∈ u, A i) (∑ i ∈ u, A' i) x := by
  simpa using (HasStrictFDerivAt.sum h).hasStrictDerivAt

theorem HasDerivWithinAt.fun_sum (h : ∀ i ∈ u, HasDerivWithinAt (A i) (A' i) s x) :
#print axioms HasDerivWithinAt.fun_sum
    HasDerivWithinAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) s x :=
  HasDerivAtFilter.fun_sum h

theorem HasDerivWithinAt.sum (h : ∀ i ∈ u, HasDerivWithinAt (A i) (A' i) s x) :
#print axioms HasDerivWithinAt.sum
    HasDerivWithinAt (∑ i ∈ u, A i) (∑ i ∈ u, A' i) s x :=
  HasDerivAtFilter.sum h

theorem HasDerivAt.fun_sum (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) x) :
#print axioms HasDerivAt.fun_sum
    HasDerivAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x :=
  HasDerivAtFilter.fun_sum h

theorem HasDerivAt.sum (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) x) :
#print axioms HasDerivAt.sum
    HasDerivAt (∑ i ∈ u, A i) (∑ i ∈ u, A' i) x :=
  HasDerivAtFilter.sum h

theorem derivWithin_fun_sum (h : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (A i) s x) :
#print axioms derivWithin_fun_sum
    derivWithin (fun y ↦ ∑ i ∈ u, A i y) s x = ∑ i ∈ u, derivWithin (A i) s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (HasDerivWithinAt.fun_sum fun i hi ↦ (h i hi).hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

theorem derivWithin_sum (h : ∀ i ∈ u, DifferentiableWithinAt 𝕜 (A i) s x) :
#print axioms derivWithin_sum
    derivWithin (∑ i ∈ u, A i) s x = ∑ i ∈ u, derivWithin (A i) s x := by
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · exact (HasDerivWithinAt.sum fun i hi ↦ (h i hi).hasDerivWithinAt).derivWithin hsx
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

@[simp]
theorem deriv_fun_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) :
#print axioms deriv_fun_sum
    deriv (fun y ↦ ∑ i ∈ u, A i y) x = ∑ i ∈ u, deriv (A i) x :=
  (HasDerivAt.fun_sum fun i hi ↦ (h i hi).hasDerivAt).deriv

@[simp]
theorem deriv_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) :
#print axioms deriv_sum
    deriv (∑ i ∈ u, A i) x = ∑ i ∈ u, deriv (A i) x :=
  (HasDerivAt.sum fun i hi ↦ (h i hi).hasDerivAt).deriv

end Sum

section Neg

/-! ### Derivative of the negative of a function -/

@[to_fun]
theorem HasDerivAtFilter.neg (h : HasDerivAtFilter f f' x L) :
#print axioms HasDerivAtFilter.neg
    HasDerivAtFilter (-f) (-f') x L := by simpa using (HasFDerivAtFilter.neg h).hasDerivAtFilter

@[to_fun]
theorem HasDerivWithinAt.neg (h : HasDerivWithinAt f f' s x) :
#print axioms HasDerivWithinAt.neg
    HasDerivWithinAt (-f) (-f') s x :=
  HasDerivAtFilter.neg h

@[to_fun]
theorem HasDerivAt.neg (h : HasDerivAt f f' x) : HasDerivAt (-f) (-f') x :=
#print axioms HasDerivAt.neg
  HasDerivAtFilter.neg h

@[to_fun]
theorem HasStrictDerivAt.neg (h : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.neg
    HasStrictDerivAt (-f) (-f') x := by simpa using (HasStrictFDerivAt.neg h).hasStrictDerivAt

@[to_fun]
theorem derivWithin.neg : derivWithin (-f) s x = -derivWithin f s x := by
#print axioms derivWithin.neg
  by_cases hsx : UniqueDiffWithinAt 𝕜 s x
  · simp only [derivWithin, fderivWithin_neg hsx, ContinuousLinearMap.neg_apply]
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hsx]

@[to_fun]
theorem deriv.neg : deriv (-f) x = -deriv f x := by
#print axioms deriv.neg
  simp only [deriv, fderiv_neg, ContinuousLinearMap.neg_apply]

@[to_fun (attr := simp)]
theorem deriv.neg' : (deriv (-f)) = fun x ↦ -deriv f x :=
#print axioms deriv.neg
  funext fun _ ↦ deriv.neg

end Neg

section Neg2

/-! ### Derivative of the negation function (i.e `Neg.neg`) -/

variable (s x L)

theorem hasDerivAtFilter_neg : HasDerivAtFilter Neg.neg (-1) x L :=
#print axioms hasDerivAtFilter_neg
  HasDerivAtFilter.neg <| hasDerivAtFilter_id _ _

theorem hasDerivWithinAt_neg : HasDerivWithinAt Neg.neg (-1) s x :=
#print axioms hasDerivWithinAt_neg
  hasDerivAtFilter_neg _ _

theorem hasDerivAt_neg : HasDerivAt Neg.neg (-1) x :=
#print axioms hasDerivAt_neg
  hasDerivAtFilter_neg _ _

theorem hasDerivAt_neg' : HasDerivAt (fun x ↦ -x) (-1) x :=
#print axioms hasDerivAt_neg
  hasDerivAtFilter_neg _ _

theorem hasStrictDerivAt_neg : HasStrictDerivAt Neg.neg (-1) x :=
#print axioms hasStrictDerivAt_neg
  HasStrictDerivAt.neg <| hasStrictDerivAt_id _

theorem deriv_neg : deriv Neg.neg x = -1 :=
#print axioms deriv_neg
  HasDerivAt.deriv (hasDerivAt_neg x)

@[simp]
theorem deriv_neg' : deriv (Neg.neg : 𝕜 → 𝕜) = fun _ ↦ -1 :=
#print axioms deriv_neg
  funext deriv_neg

@[simp]
theorem deriv_neg'' : deriv (fun x : 𝕜 ↦ -x) x = -1 :=
#print axioms deriv_neg
  deriv_neg x

theorem derivWithin_neg (hxs : UniqueDiffWithinAt 𝕜 s x) : derivWithin Neg.neg s x = -1 :=
#print axioms derivWithin_neg
  (hasDerivWithinAt_neg x s).derivWithin hxs

theorem differentiable_neg : Differentiable 𝕜 (Neg.neg : 𝕜 → 𝕜) :=
#print axioms differentiable_neg
  Differentiable.neg differentiable_id

theorem differentiableOn_neg : DifferentiableOn 𝕜 (Neg.neg : 𝕜 → 𝕜) s :=
#print axioms differentiableOn_neg
  DifferentiableOn.neg differentiableOn_id

lemma differentiableAt_comp_neg {a : 𝕜} :
#print axioms differentiableAt_comp_neg
    DifferentiableAt 𝕜 (fun x ↦ f (-x)) a ↔ DifferentiableAt 𝕜 f (-a) := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.comp a differentiable_neg.differentiableAt⟩
  convert ((neg_neg a).symm ▸ H).comp (-a) differentiable_neg.differentiableAt
  ext
  simp only [Function.comp_apply, neg_neg]

lemma differentiableAt_iff_comp_neg {a : 𝕜} :
#print axioms differentiableAt_iff_comp_neg
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ f (-x)) (-a) := by
  simp_rw [← differentiableAt_comp_neg, neg_neg]

end Neg2

section Sub

/-! ### Derivative of the difference of two functions -/

@[to_fun]
theorem HasDerivAtFilter.sub (hf : HasDerivAtFilter f f' x L) (hg : HasDerivAtFilter g g' x L) :
#print axioms HasDerivAtFilter.sub
    HasDerivAtFilter (f - g) (f' - g') x L := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[to_fun]
theorem HasDerivWithinAt.sub (hf : HasDerivWithinAt f f' s x)
#print axioms HasDerivWithinAt.sub
    (hg : HasDerivWithinAt g g' s x) : HasDerivWithinAt (f - g) (f' - g') s x :=
  HasDerivAtFilter.sub hf hg

@[to_fun]
theorem HasDerivAt.sub (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
#print axioms HasDerivAt.sub
    HasDerivAt (f - g) (f' - g') x :=
  HasDerivAtFilter.sub hf hg

@[to_fun]
theorem HasStrictDerivAt.sub (hf : HasStrictDerivAt f f' x) (hg : HasStrictDerivAt g g' x) :
#print axioms HasStrictDerivAt.sub
    HasStrictDerivAt (f - g) (f' - g') x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem derivWithin_fun_sub (hf : DifferentiableWithinAt 𝕜 f s x)
#print axioms derivWithin_fun_sub
    (hg : DifferentiableWithinAt 𝕜 g s x) :
    derivWithin (fun y ↦ f y - g y) s x = derivWithin f s x - derivWithin g s x := by
  simp only [sub_eq_add_neg, derivWithin_fun_add hf hg.fun_neg, derivWithin.fun_neg]

theorem derivWithin_sub (hf : DifferentiableWithinAt 𝕜 f s x)
#print axioms derivWithin_sub
    (hg : DifferentiableWithinAt 𝕜 g s x) :
    derivWithin (f - g) s x = derivWithin f s x - derivWithin g s x :=
  derivWithin_fun_sub hf hg

@[simp]
theorem deriv_fun_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
#print axioms deriv_fun_sub
    deriv (fun y ↦ f y - g y) x = deriv f x - deriv g x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

@[simp]
theorem deriv_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
#print axioms deriv_sub
    deriv (f - g) x = deriv f x - deriv g x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

@[simp]
theorem hasDerivAtFilter_sub_const_iff (c : F) :
#print axioms hasDerivAtFilter_sub_const_iff
    HasDerivAtFilter (fun x ↦ f x - c) f' x L ↔ HasDerivAtFilter f f' x L :=
  hasFDerivAtFilter_sub_const_iff c

alias ⟨_, HasDerivAtFilter.sub_const⟩ := hasDerivAtFilter_sub_const_iff

@[simp]
theorem hasDerivWithinAt_sub_const_iff (c : F) :
#print axioms hasDerivWithinAt_sub_const_iff
    HasDerivWithinAt (f · - c) f' s x ↔ HasDerivWithinAt f f' s x :=
  hasDerivAtFilter_sub_const_iff c

alias ⟨_, HasDerivWithinAt.sub_const⟩ := hasDerivWithinAt_sub_const_iff

@[simp]
theorem hasDerivAt_sub_const_iff (c : F) : HasDerivAt (f · - c) f' x ↔ HasDerivAt f f' x :=
#print axioms hasDerivAt_sub_const_iff
  hasDerivAtFilter_sub_const_iff c

alias ⟨_, HasDerivAt.sub_const⟩ := hasDerivAt_sub_const_iff

theorem derivWithin_sub_const (c : F) :
#print axioms derivWithin_sub_const
    derivWithin (fun y ↦ f y - c) s x = derivWithin f s x := by
  simp only [derivWithin, fderivWithin_sub_const]

@[simp]
theorem derivWithin_sub_const_fun (c : F) : derivWithin (f · - c) = derivWithin f := by
#print axioms derivWithin_sub_const_fun
  ext
  apply derivWithin_sub_const

theorem deriv_sub_const (c : F) : deriv (fun y ↦ f y - c) x = deriv f x := by
#print axioms deriv_sub_const
  simp only [deriv, fderiv_sub_const]

@[simp]
theorem deriv_sub_const_fun (c : F) : deriv (f · - c) = deriv f := by
#print axioms deriv_sub_const_fun
  ext
  apply deriv_sub_const

theorem HasDerivAtFilter.const_sub (c : F) (hf : HasDerivAtFilter f f' x L) :
#print axioms HasDerivAtFilter.const_sub
    HasDerivAtFilter (fun x ↦ c - f x) (-f') x L := by
  simpa only [sub_eq_add_neg] using hf.neg.const_add c

nonrec theorem HasDerivWithinAt.const_sub (c : F) (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun x ↦ c - f x) (-f') s x :=
  hf.const_sub c

theorem HasStrictDerivAt.const_sub (c : F) (hf : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.const_sub
    HasStrictDerivAt (fun x ↦ c - f x) (-f') x := by
  simpa only [sub_eq_add_neg] using hf.neg.const_add c

nonrec theorem HasDerivAt.const_sub (c : F) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x ↦ c - f x) (-f') x :=
  hf.const_sub c

theorem derivWithin_const_sub (c : F) :
#print axioms derivWithin_const_sub
    derivWithin (fun y ↦ c - f y) s x = -derivWithin f s x := by
  simp [sub_eq_add_neg, derivWithin.fun_neg]

theorem deriv_const_sub (c : F) : deriv (fun y ↦ c - f y) x = -deriv f x := by
#print axioms deriv_const_sub
  simp only [← derivWithin_univ, derivWithin_const_sub]

lemma differentiableAt_comp_sub_const {a b : 𝕜} :
#print axioms differentiableAt_comp_sub_const
    DifferentiableAt 𝕜 (fun x ↦ f (x - b)) a ↔ DifferentiableAt 𝕜 f (a - b) := by
  simp [sub_eq_add_neg, differentiableAt_comp_add_const]

lemma differentiableAt_comp_const_sub {a b : 𝕜} :
#print axioms differentiableAt_comp_const_sub
    DifferentiableAt 𝕜 (fun x ↦ f (b - x)) a ↔ DifferentiableAt 𝕜 f (b - a) := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.comp a (differentiable_id.const_sub _).differentiableAt⟩
  convert ((sub_sub_cancel _ a).symm ▸ H).comp (b - a)
    (differentiable_id.const_sub _).differentiableAt
  ext
  simp

lemma differentiableAt_iff_comp_sub_const {a b : 𝕜} :
#print axioms differentiableAt_iff_comp_sub_const
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ f (x - b)) (a + b) := by
  simp [sub_eq_add_neg, differentiableAt_comp_add_const]

lemma differentiableAt_iff_comp_const_sub {a b : 𝕜} :
#print axioms differentiableAt_iff_comp_const_sub
    DifferentiableAt 𝕜 f a ↔ DifferentiableAt 𝕜 (fun x ↦ f (b - x)) (b - a) := by
  simp [differentiableAt_comp_const_sub]

end Sub

#print axioms derivWithin_fun_add
#print axioms derivWithin_add
#print axioms deriv_fun_add
#print axioms deriv_add
#print axioms hasDerivAtFilter_add_const_iff
#print axioms hasStrictDerivAt_add_const_iff
#print axioms hasDerivWithinAt_add_const_iff
#print axioms hasDerivAt_add_const_iff
#print axioms derivWithin_add_const
#print axioms deriv_add_const
#print axioms deriv_add_const'
#print axioms hasDerivAtFilter_const_add_iff
#print axioms hasStrictDerivAt_const_add_iff
#print axioms hasDerivWithinAt_const_add_iff
#print axioms hasDerivAt_const_add_iff
#print axioms derivWithin_const_add
#print axioms derivWithin_const_add_fun
#print axioms deriv_const_add
#print axioms deriv_const_add'
#print axioms differentiableAt_comp_add_const
#print axioms differentiableAt_iff_comp_const_add
#print axioms differentiableAt_iff_comp_add_const
#print axioms HasDerivAtFilter.fun_sum
#print axioms HasDerivAtFilter.sum
#print axioms HasStrictDerivAt.fun_sum
#print axioms HasStrictDerivAt.sum
#print axioms HasDerivWithinAt.fun_sum
#print axioms HasDerivWithinAt.sum
#print axioms HasDerivAt.fun_sum
#print axioms HasDerivAt.sum
#print axioms derivWithin_fun_sum
#print axioms derivWithin_sum
#print axioms deriv_fun_sum
#print axioms deriv_sum
#print axioms HasDerivAtFilter.neg
#print axioms HasDerivWithinAt.neg
#print axioms HasDerivAt.neg
#print axioms HasStrictDerivAt.neg
#print axioms derivWithin.neg
#print axioms deriv.neg
#print axioms deriv.neg'
#print axioms hasDerivAtFilter_neg
#print axioms hasDerivWithinAt_neg
#print axioms hasDerivAt_neg
#print axioms hasDerivAt_neg'
#print axioms hasStrictDerivAt_neg
#print axioms deriv_neg
#print axioms deriv_neg'
#print axioms deriv_neg''
#print axioms derivWithin_neg
#print axioms differentiable_neg
#print axioms differentiableOn_neg
#print axioms differentiableAt_comp_neg
#print axioms differentiableAt_iff_comp_neg
#print axioms HasDerivAtFilter.sub
#print axioms HasDerivWithinAt.sub
#print axioms HasDerivAt.sub
#print axioms HasStrictDerivAt.sub
#print axioms derivWithin_fun_sub
#print axioms derivWithin_sub
#print axioms deriv_fun_sub
#print axioms deriv_sub
#print axioms hasDerivAtFilter_sub_const_iff
#print axioms hasDerivWithinAt_sub_const_iff
#print axioms hasDerivAt_sub_const_iff
#print axioms derivWithin_sub_const
#print axioms derivWithin_sub_const_fun
#print axioms deriv_sub_const
#print axioms deriv_sub_const_fun
#print axioms HasDerivAtFilter.const_sub
#print axioms HasStrictDerivAt.const_sub
#print axioms derivWithin_const_sub
#print axioms deriv_const_sub
#print axioms differentiableAt_comp_sub_const
#print axioms differentiableAt_comp_const_sub
#print axioms differentiableAt_iff_comp_sub_const
#print axioms differentiableAt_iff_comp_const_sub

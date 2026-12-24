/-
Copyright (c) 2019 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Fréchet derivative of constant functions

This file contains the usual formulas (and existence assertions) for the derivative of constant
functions, including various special cases such as the functions `0`, `1`, `Nat.cast n`,
`Int.cast z`, and other numerals.

## Tags

derivative, differentiable, Fréchet, calculus

-/

public section

open Asymptotics Function Filter Set Metric
open scoped Topology NNReal ENNReal

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable {f : E → F} {x : E} {s : Set E}

section Const

@[fun_prop]
theorem hasStrictFDerivAt_const (c : F) (x : E) :
#print axioms hasStrictFDerivAt_const
    HasStrictFDerivAt (fun _ => c) (0 : E →L[𝕜] F) x :=
  .of_isLittleOTVS <| (IsLittleOTVS.zero _ _).congr_left fun _ => by simp

@[fun_prop]
theorem hasStrictFDerivAt_zero (x : E) :
#print axioms hasStrictFDerivAt_zero
    HasStrictFDerivAt (0 : E → F) (0 : E →L[𝕜] F) x := hasStrictFDerivAt_const _ _

@[fun_prop]
theorem hasStrictFDerivAt_one [One F] (x : E) :
#print axioms hasStrictFDerivAt_one
    HasStrictFDerivAt (1 : E → F) (0 : E →L[𝕜] F) x := hasStrictFDerivAt_const _ _

@[fun_prop]
theorem hasStrictFDerivAt_natCast [NatCast F] (n : ℕ) (x : E) :
#print axioms hasStrictFDerivAt_natCast
    HasStrictFDerivAt (n : E → F) (0 : E →L[𝕜] F) x := hasStrictFDerivAt_const _ _

@[fun_prop]
theorem hasStrictFDerivAt_intCast [IntCast F] (z : ℤ) (x : E) :
#print axioms hasStrictFDerivAt_intCast
    HasStrictFDerivAt (z : E → F) (0 : E →L[𝕜] F) x := hasStrictFDerivAt_const _ _

@[fun_prop]
theorem hasStrictFDerivAt_ofNat (n : ℕ) [OfNat F n] (x : E) :
#print axioms hasStrictFDerivAt_ofNat
    HasStrictFDerivAt (ofNat(n) : E → F) (0 : E →L[𝕜] F) x := hasStrictFDerivAt_const _ _

theorem hasFDerivAtFilter_const (c : F) (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_const
    HasFDerivAtFilter (fun _ => c) (0 : E →L[𝕜] F) x L :=
  .of_isLittleOTVS <| (IsLittleOTVS.zero _ _).congr_left fun _ => by simp

theorem hasFDerivAtFilter_zero (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_zero
    HasFDerivAtFilter (0 : E → F) (0 : E →L[𝕜] F) x L := hasFDerivAtFilter_const _ _ _

theorem hasFDerivAtFilter_one [One F] (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_one
    HasFDerivAtFilter (1 : E → F) (0 : E →L[𝕜] F) x L := hasFDerivAtFilter_const _ _ _

theorem hasFDerivAtFilter_natCast [NatCast F] (n : ℕ) (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_natCast
    HasFDerivAtFilter (n : E → F) (0 : E →L[𝕜] F) x L :=
  hasFDerivAtFilter_const _ _ _

theorem hasFDerivAtFilter_intCast [IntCast F] (z : ℤ) (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_intCast
    HasFDerivAtFilter (z : E → F) (0 : E →L[𝕜] F) x L :=
  hasFDerivAtFilter_const _ _ _

theorem hasFDerivAtFilter_ofNat (n : ℕ) [OfNat F n] (x : E) (L : Filter E) :
#print axioms hasFDerivAtFilter_ofNat
    HasFDerivAtFilter (ofNat(n) : E → F) (0 : E →L[𝕜] F) x L :=
  hasFDerivAtFilter_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_const (c : F) (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_const
    HasFDerivWithinAt (fun _ => c) (0 : E →L[𝕜] F) s x :=
  hasFDerivAtFilter_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_zero (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_zero
    HasFDerivWithinAt (0 : E → F) (0 : E →L[𝕜] F) s x := hasFDerivWithinAt_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_one [One F] (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_one
    HasFDerivWithinAt (1 : E → F) (0 : E →L[𝕜] F) s x := hasFDerivWithinAt_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_natCast [NatCast F] (n : ℕ) (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_natCast
    HasFDerivWithinAt (n : E → F) (0 : E →L[𝕜] F) s x :=
  hasFDerivWithinAt_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_intCast [IntCast F] (z : ℤ) (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_intCast
    HasFDerivWithinAt (z : E → F) (0 : E →L[𝕜] F) s x :=
  hasFDerivWithinAt_const _ _ _

@[fun_prop]
theorem hasFDerivWithinAt_ofNat (n : ℕ) [OfNat F n] (x : E) (s : Set E) :
#print axioms hasFDerivWithinAt_ofNat
    HasFDerivWithinAt (ofNat(n) : E → F) (0 : E →L[𝕜] F) s x :=
  hasFDerivWithinAt_const _ _ _

@[fun_prop]
theorem hasFDerivAt_const (c : F) (x : E) : HasFDerivAt (fun _ => c) (0 : E →L[𝕜] F) x :=
#print axioms hasFDerivAt_const
  hasFDerivAtFilter_const _ _ _

@[fun_prop]
theorem hasFDerivAt_zero (x : E) :
#print axioms hasFDerivAt_zero
    HasFDerivAt (0 : E → F) (0 : E →L[𝕜] F) x := hasFDerivAt_const _ _

@[fun_prop]
theorem hasFDerivAt_one [One F] (x : E) :
#print axioms hasFDerivAt_one
    HasFDerivAt (1 : E → F) (0 : E →L[𝕜] F) x := hasFDerivAt_const _ _

@[fun_prop]
theorem hasFDerivAt_natCast [NatCast F] (n : ℕ) (x : E) :
#print axioms hasFDerivAt_natCast
    HasFDerivAt (n : E → F) (0 : E →L[𝕜] F) x := hasFDerivAt_const _ _

@[fun_prop]
theorem hasFDerivAt_intCast [IntCast F] (z : ℤ) (x : E) :
#print axioms hasFDerivAt_intCast
    HasFDerivAt (z : E → F) (0 : E →L[𝕜] F) x := hasFDerivAt_const _ _

@[fun_prop]
theorem hasFDerivAt_ofNat (n : ℕ) [OfNat F n] (x : E) :
#print axioms hasFDerivAt_ofNat
    HasFDerivAt (ofNat(n) : E → F) (0 : E →L[𝕜] F) x := hasFDerivAt_const _ _

@[simp, fun_prop]
theorem differentiableAt_const (c : F) : DifferentiableAt 𝕜 (fun _ => c) x :=
#print axioms differentiableAt_const
  ⟨0, hasFDerivAt_const c x⟩

@[simp, fun_prop]
theorem differentiableAt_zero (x : E) :
#print axioms differentiableAt_zero
    DifferentiableAt 𝕜 (0 : E → F) x := differentiableAt_const _

@[simp, fun_prop]
theorem differentiableAt_one [One F] (x : E) :
#print axioms differentiableAt_one
    DifferentiableAt 𝕜 (1 : E → F) x := differentiableAt_const _

@[simp, fun_prop]
theorem differentiableAt_natCast [NatCast F] (n : ℕ) (x : E) :
#print axioms differentiableAt_natCast
    DifferentiableAt 𝕜 (n : E → F) x := differentiableAt_const _

@[simp, fun_prop]
theorem differentiableAt_intCast [IntCast F] (z : ℤ) (x : E) :
#print axioms differentiableAt_intCast
    DifferentiableAt 𝕜 (z : E → F) x := differentiableAt_const _

@[simp low, fun_prop]
theorem differentiableAt_ofNat (n : ℕ) [OfNat F n] (x : E) :
#print axioms differentiableAt_ofNat
    DifferentiableAt 𝕜 (ofNat(n) : E → F) x := differentiableAt_const _

@[fun_prop]
theorem differentiableWithinAt_const (c : F) : DifferentiableWithinAt 𝕜 (fun _ => c) s x :=
#print axioms differentiableWithinAt_const
  DifferentiableAt.differentiableWithinAt (differentiableAt_const _)

@[fun_prop]
theorem differentiableWithinAt_zero :
#print axioms differentiableWithinAt_zero
    DifferentiableWithinAt 𝕜 (0 : E → F) s x := differentiableWithinAt_const _

@[fun_prop]
theorem differentiableWithinAt_one [One F] :
#print axioms differentiableWithinAt_one
    DifferentiableWithinAt 𝕜 (1 : E → F) s x := differentiableWithinAt_const _

@[fun_prop]
theorem differentiableWithinAt_natCast [NatCast F] (n : ℕ) :
#print axioms differentiableWithinAt_natCast
    DifferentiableWithinAt 𝕜 (n : E → F) s x := differentiableWithinAt_const _

@[fun_prop]
theorem differentiableWithinAt_intCast [IntCast F] (z : ℤ) :
#print axioms differentiableWithinAt_intCast
    DifferentiableWithinAt 𝕜 (z : E → F) s x := differentiableWithinAt_const _

@[fun_prop]
theorem differentiableWithinAt_ofNat (n : ℕ) [OfNat F n] :
#print axioms differentiableWithinAt_ofNat
    DifferentiableWithinAt 𝕜 (ofNat(n) : E → F) s x := differentiableWithinAt_const _

theorem fderivWithin_const_apply (c : F) : fderivWithin 𝕜 (fun _ => c) s x = 0 := by
#print axioms fderivWithin_const_apply
  rw [fderivWithin, if_pos]
  apply hasFDerivWithinAt_const

@[simp]
theorem fderivWithin_fun_const (c : F) : fderivWithin 𝕜 (fun _ ↦ c) s = 0 := by
#print axioms fderivWithin_fun_const
  ext
  rw [fderivWithin_const_apply, Pi.zero_apply]

@[simp]
theorem fderivWithin_const (c : F) : fderivWithin 𝕜 (Function.const E c) s = 0 :=
#print axioms fderivWithin_const
  fderivWithin_fun_const c

@[simp]
theorem fderivWithin_zero : fderivWithin 𝕜 (0 : E → F) s = 0 := fderivWithin_const _
#print axioms fderivWithin_zero

@[simp]
theorem fderivWithin_one [One F] : fderivWithin 𝕜 (1 : E → F) s = 0 := fderivWithin_const _
#print axioms fderivWithin_one

@[simp]
theorem fderivWithin_natCast [NatCast F] (n : ℕ) : fderivWithin 𝕜 (n : E → F) s = 0 :=
#print axioms fderivWithin_natCast
  fderivWithin_const _

@[simp]
theorem fderivWithin_intCast [IntCast F] (z : ℤ) : fderivWithin 𝕜 (z : E → F) s = 0 :=
#print axioms fderivWithin_intCast
  fderivWithin_const _

@[simp low]
theorem fderivWithin_ofNat (n : ℕ) [OfNat F n] : fderivWithin 𝕜 (ofNat(n) : E → F) s = 0 :=
#print axioms fderivWithin_ofNat
  fderivWithin_const _

theorem fderiv_const_apply (c : F) : fderiv 𝕜 (fun _ => c) x = 0 := by
#print axioms fderiv_const_apply
  rw [fderiv, fderivWithin_const_apply]

@[simp]
theorem fderiv_fun_const (c : F) : fderiv 𝕜 (fun _ : E => c) = 0 := by
#print axioms fderiv_fun_const
  rw [← fderivWithin_univ, fderivWithin_fun_const]

@[simp]
theorem fderiv_const (c : F) : fderiv 𝕜 (Function.const E c) = 0 :=
#print axioms fderiv_const
  fderiv_fun_const c

@[simp]
theorem fderiv_zero : fderiv 𝕜 (0 : E → F) = 0 := fderiv_const _
#print axioms fderiv_zero

@[simp]
theorem fderiv_one [One F] : fderiv 𝕜 (1 : E → F) = 0 := fderiv_const _
#print axioms fderiv_one

@[simp]
theorem fderiv_natCast [NatCast F] (n : ℕ) : fderiv 𝕜 (n : E → F) = 0 := fderiv_const _
#print axioms fderiv_natCast

@[simp]
theorem fderiv_intCast [IntCast F] (z : ℤ) : fderiv 𝕜 (z : E → F) = 0 := fderiv_const _
#print axioms fderiv_intCast

@[simp low]
theorem fderiv_ofNat (n : ℕ) [OfNat F n] : fderiv 𝕜 (ofNat(n) : E → F) = 0 := fderiv_const _
#print axioms fderiv_ofNat

@[simp, fun_prop]
theorem differentiable_const (c : F) : Differentiable 𝕜 fun _ : E => c := fun _ =>
#print axioms differentiable_const
  differentiableAt_const _

@[simp, fun_prop]
theorem differentiable_zero :
#print axioms differentiable_zero
    Differentiable 𝕜 (0 : E → F) := differentiable_const _

@[simp, fun_prop]
theorem differentiable_one [One F] :
#print axioms differentiable_one
    Differentiable 𝕜 (1 : E → F) := differentiable_const _

@[simp, fun_prop]
theorem differentiable_natCast [NatCast F] (n : ℕ) :
#print axioms differentiable_natCast
    Differentiable 𝕜 (n : E → F) := differentiable_const _

@[simp, fun_prop]
theorem differentiable_intCast [IntCast F] (z : ℤ) :
#print axioms differentiable_intCast
    Differentiable 𝕜 (z : E → F) := differentiable_const _

@[simp low, fun_prop]
theorem differentiable_ofNat (n : ℕ) [OfNat F n] :
#print axioms differentiable_ofNat
    Differentiable 𝕜 (ofNat(n) : E → F) := differentiable_const _

@[simp, fun_prop]
theorem differentiableOn_const (c : F) : DifferentiableOn 𝕜 (fun _ => c) s :=
#print axioms differentiableOn_const
  (differentiable_const _).differentiableOn

@[simp, fun_prop]
theorem differentiableOn_zero :
#print axioms differentiableOn_zero
    DifferentiableOn 𝕜 (0 : E → F) s := differentiableOn_const _

@[simp, fun_prop]
theorem differentiableOn_one [One F] :
#print axioms differentiableOn_one
    DifferentiableOn 𝕜 (1 : E → F) s := differentiableOn_const _

@[simp, fun_prop]
theorem differentiableOn_natCast [NatCast F] (n : ℕ) :
#print axioms differentiableOn_natCast
    DifferentiableOn 𝕜 (n : E → F) s := differentiableOn_const _

@[simp, fun_prop]
theorem differentiableOn_intCast [IntCast F] (z : ℤ) :
#print axioms differentiableOn_intCast
    DifferentiableOn 𝕜 (z : E → F) s := differentiableOn_const _

@[simp low, fun_prop]
theorem differentiableOn_ofNat (n : ℕ) [OfNat F n] :
#print axioms differentiableOn_ofNat
    DifferentiableOn 𝕜 (ofNat(n) : E → F) s := differentiableOn_const _

@[fun_prop]
theorem hasFDerivWithinAt_singleton (f : E → F) (x : E) :
#print axioms hasFDerivWithinAt_singleton
    HasFDerivWithinAt f (0 : E →L[𝕜] F) {x} x := by
  refine .of_not_accPt ?_
  rw [accPt_iff_clusterPt, inf_principal]
  simp [ClusterPt]

@[fun_prop]
theorem hasFDerivWithinAt_of_subsingleton [h : Subsingleton E] (f : E → F) (s : Set E) (x : E) :
#print axioms hasFDerivWithinAt_of_subsingleton
    HasFDerivWithinAt f (0 : E →L[𝕜] F) s x := by
  obtain rfl | ⟨a, rfl⟩ := s.eq_empty_or_singleton_of_subsingleton
  · simp
  · exact HasFDerivWithinAt.singleton

@[fun_prop]
theorem hasFDerivAt_of_subsingleton [h : Subsingleton E] (f : E → F) (x : E) :
#print axioms hasFDerivAt_of_subsingleton
    HasFDerivAt f (0 : E →L[𝕜] F) x := by
  rw [← hasFDerivWithinAt_univ, subsingleton_univ.eq_singleton_of_mem (mem_univ x)]
  exact hasFDerivWithinAt_singleton f x

theorem differentiable_of_subsingleton [Subsingleton E] {f : E → F} : Differentiable 𝕜 f :=
#print axioms differentiable_of_subsingleton
  fun x ↦ (hasFDerivAt_of_subsingleton f x (𝕜 := 𝕜)).differentiableAt

@[fun_prop]
theorem differentiableOn_singleton : DifferentiableOn 𝕜 f {x} :=
#print axioms differentiableOn_singleton
  forall_eq.2 (hasFDerivWithinAt_singleton f x).differentiableWithinAt

@[fun_prop]
theorem Set.Subsingleton.differentiableOn (hs : s.Subsingleton) : DifferentiableOn 𝕜 f s :=
#print axioms Set.Subsingleton.differentiableOn
  hs.induction_on differentiableOn_empty fun _ => differentiableOn_singleton

theorem hasFDerivAt_zero_of_eventually_const (c : F) (hf : f =ᶠ[𝓝 x] fun _ => c) :
#print axioms hasFDerivAt_zero_of_eventually_const
    HasFDerivAt f (0 : E →L[𝕜] F) x :=
  (hasFDerivAt_const _ _).congr_of_eventuallyEq hf

end Const

theorem differentiableWithinAt_of_isInvertible_fderivWithin
#print axioms differentiableWithinAt_of_isInvertible_fderivWithin
    (hf : (fderivWithin 𝕜 f s x).IsInvertible) : DifferentiableWithinAt 𝕜 f s x := by
  contrapose hf
  rw [fderivWithin_zero_of_not_differentiableWithinAt hf]
  contrapose! hf
  rcases ContinuousLinearMap.isInvertible_zero_iff.1 hf with ⟨hE, hF⟩
  exact (hasFDerivAt_of_subsingleton _ _).differentiableAt.differentiableWithinAt

theorem differentiableAt_of_isInvertible_fderiv
#print axioms differentiableAt_of_isInvertible_fderiv
    (hf : (fderiv 𝕜 f x).IsInvertible) : DifferentiableAt 𝕜 f x := by
  simp only [← differentiableWithinAt_univ, ← fderivWithin_univ] at hf ⊢
  exact differentiableWithinAt_of_isInvertible_fderivWithin hf

/-! ### Support of derivatives -/

section Support
variable (𝕜)

theorem HasStrictFDerivAt.of_notMem_tsupport (h : x ∉ tsupport f) :
#print axioms HasStrictFDerivAt.of_notMem_tsupport
    HasStrictFDerivAt f (0 : E →L[𝕜] F) x := by
  rw [notMem_tsupport_iff_eventuallyEq] at h
  exact (hasStrictFDerivAt_const (0 : F) x).congr_of_eventuallyEq h.symm

theorem HasFDerivAt.of_notMem_tsupport (h : x ∉ tsupport f) :
#print axioms HasFDerivAt.of_notMem_tsupport
    HasFDerivAt f (0 : E →L[𝕜] F) x :=
  (HasStrictFDerivAt.of_notMem_tsupport 𝕜 h).hasFDerivAt

theorem HasFDerivWithinAt.of_notMem_tsupport {s : Set E} {x : E} (h : x ∉ tsupport f) :
#print axioms HasFDerivWithinAt.of_notMem_tsupport
    HasFDerivWithinAt f (0 : E →L[𝕜] F) s x :=
  (HasFDerivAt.of_notMem_tsupport 𝕜 h).hasFDerivWithinAt

theorem fderiv_of_notMem_tsupport (h : x ∉ tsupport f) : fderiv 𝕜 f x = 0 := by
#print axioms fderiv_of_notMem_tsupport
  rw [notMem_tsupport_iff_eventuallyEq] at h
  simp [h.fderiv_eq]

theorem support_fderiv_subset : support (fderiv 𝕜 f) ⊆ tsupport f := fun x ↦ by
#print axioms support_fderiv_subset
  rw [← not_imp_not, notMem_support]
  exact fderiv_of_notMem_tsupport _

theorem tsupport_fderiv_subset : tsupport (fderiv 𝕜 f) ⊆ tsupport f :=
#print axioms tsupport_fderiv_subset
  closure_minimal (support_fderiv_subset 𝕜) isClosed_closure

theorem tsupport_fderiv_apply_subset (v : E) : tsupport (fderiv 𝕜 f · v) ⊆ tsupport f :=
#print axioms tsupport_fderiv_apply_subset
  (tsupport_comp_subset (g := fun L : E →L[𝕜] F ↦ L v) rfl _).trans (tsupport_fderiv_subset 𝕜)

protected theorem HasCompactSupport.fderiv (hf : HasCompactSupport f) :
#print axioms HasCompactSupport.fderiv
    HasCompactSupport (fderiv 𝕜 f) :=
  hf.mono' <| support_fderiv_subset 𝕜

protected theorem HasCompactSupport.fderiv_apply (hf : HasCompactSupport f) (v : E) :
#print axioms HasCompactSupport.fderiv_apply
    HasCompactSupport (fderiv 𝕜 f · v) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset 𝕜 v)

end Support


end

#print axioms hasStrictFDerivAt_const
#print axioms hasStrictFDerivAt_zero
#print axioms hasStrictFDerivAt_one
#print axioms hasStrictFDerivAt_natCast
#print axioms hasStrictFDerivAt_intCast
#print axioms hasStrictFDerivAt_ofNat
#print axioms hasFDerivAtFilter_const
#print axioms hasFDerivAtFilter_zero
#print axioms hasFDerivAtFilter_one
#print axioms hasFDerivAtFilter_natCast
#print axioms hasFDerivAtFilter_intCast
#print axioms hasFDerivAtFilter_ofNat
#print axioms hasFDerivWithinAt_const
#print axioms hasFDerivWithinAt_zero
#print axioms hasFDerivWithinAt_one
#print axioms hasFDerivWithinAt_natCast
#print axioms hasFDerivWithinAt_intCast
#print axioms hasFDerivWithinAt_ofNat
#print axioms hasFDerivAt_const
#print axioms hasFDerivAt_zero
#print axioms hasFDerivAt_one
#print axioms hasFDerivAt_natCast
#print axioms hasFDerivAt_intCast
#print axioms hasFDerivAt_ofNat
#print axioms differentiableAt_const
#print axioms differentiableAt_zero
#print axioms differentiableAt_one
#print axioms differentiableAt_natCast
#print axioms differentiableAt_intCast
#print axioms differentiableAt_ofNat
#print axioms differentiableWithinAt_const
#print axioms differentiableWithinAt_zero
#print axioms differentiableWithinAt_one
#print axioms differentiableWithinAt_natCast
#print axioms differentiableWithinAt_intCast
#print axioms differentiableWithinAt_ofNat
#print axioms fderivWithin_const_apply
#print axioms fderivWithin_fun_const
#print axioms fderivWithin_const
#print axioms fderivWithin_zero
#print axioms fderivWithin_one
#print axioms fderivWithin_natCast
#print axioms fderivWithin_intCast
#print axioms fderivWithin_ofNat
#print axioms fderiv_const_apply
#print axioms fderiv_fun_const
#print axioms fderiv_const
#print axioms fderiv_zero
#print axioms fderiv_one
#print axioms fderiv_natCast
#print axioms fderiv_intCast
#print axioms fderiv_ofNat
#print axioms differentiable_const
#print axioms differentiable_zero
#print axioms differentiable_one
#print axioms differentiable_natCast
#print axioms differentiable_intCast
#print axioms differentiable_ofNat
#print axioms differentiableOn_const
#print axioms differentiableOn_zero
#print axioms differentiableOn_one
#print axioms differentiableOn_natCast
#print axioms differentiableOn_intCast
#print axioms differentiableOn_ofNat
#print axioms hasFDerivWithinAt_singleton
#print axioms hasFDerivWithinAt_of_subsingleton
#print axioms hasFDerivAt_of_subsingleton
#print axioms differentiable_of_subsingleton
#print axioms differentiableOn_singleton
#print axioms Set.Subsingleton.differentiableOn
#print axioms hasFDerivAt_zero_of_eventually_const
#print axioms differentiableWithinAt_of_isInvertible_fderivWithin
#print axioms differentiableAt_of_isInvertible_fderiv
#print axioms HasStrictFDerivAt.of_notMem_tsupport
#print axioms HasFDerivAt.of_notMem_tsupport
#print axioms HasFDerivWithinAt.of_notMem_tsupport
#print axioms fderiv_of_notMem_tsupport
#print axioms support_fderiv_subset
#print axioms tsupport_fderiv_subset
#print axioms tsupport_fderiv_apply_subset
#print axioms HasCompactSupport.fderiv
#print axioms HasCompactSupport.fderiv_apply

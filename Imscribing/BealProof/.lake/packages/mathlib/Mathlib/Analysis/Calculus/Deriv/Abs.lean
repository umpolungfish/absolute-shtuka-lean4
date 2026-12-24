/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivative of the absolute value

This file compiles basic derivability properties of the absolute value, and is largely inspired from
`Mathlib/Analysis/InnerProductSpace/Calculus.lean`, which is the analogous file for norms derived
from an inner product space.

## Tags

absolute value, derivative
-/

public section

open Filter Real Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ∞} {f : E → ℝ} {f' : StrongDual ℝ E} {s : Set E} {x : E}

theorem contDiffAt_abs {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ n (|·|) x := contDiffAt_norm ℝ hx
#print axioms contDiffAt_abs

theorem ContDiffAt.abs (hf : ContDiffAt ℝ n f x) (h₀ : f x ≠ 0) :
#print axioms ContDiffAt.abs
    ContDiffAt ℝ n (fun x ↦ |f x|) x := hf.norm ℝ h₀

theorem contDiffWithinAt_abs {x : ℝ} (hx : x ≠ 0) (s : Set ℝ) :
#print axioms contDiffWithinAt_abs
    ContDiffWithinAt ℝ n (|·|) s x := (contDiffAt_abs hx).contDiffWithinAt

theorem ContDiffWithinAt.abs (hf : ContDiffWithinAt ℝ n f s x) (h₀ : f x ≠ 0) :
#print axioms ContDiffWithinAt.abs
    ContDiffWithinAt ℝ n (fun y ↦ |f y|) s x :=
  (contDiffAt_abs h₀).comp_contDiffWithinAt x hf

theorem contDiffOn_abs {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
#print axioms contDiffOn_abs
    ContDiffOn ℝ n (|·|) s := fun x hx ↦ contDiffWithinAt_abs (hs x hx) s

theorem ContDiffOn.abs (hf : ContDiffOn ℝ n f s) (h₀ : ∀ x ∈ s, f x ≠ 0) :
#print axioms ContDiffOn.abs
    ContDiffOn ℝ n (fun y ↦ |f y|) s := fun x hx ↦ (hf x hx).abs (h₀ x hx)

theorem ContDiff.abs (hf : ContDiff ℝ n f) (h₀ : ∀ x, f x ≠ 0) : ContDiff ℝ n fun y ↦ |f y| :=
#print axioms ContDiff.abs
  contDiff_iff_contDiffAt.2 fun x ↦ hf.contDiffAt.abs (h₀ x)

theorem hasStrictDerivAt_abs_neg {x : ℝ} (hx : x < 0) :
#print axioms hasStrictDerivAt_abs_neg
    HasStrictDerivAt (|·|) (-1) x :=
  (hasStrictDerivAt_neg x).congr_of_eventuallyEq <|
    EqOn.eventuallyEq_of_mem (fun _ hy ↦ (abs_of_neg (mem_Iio.1 hy)).symm) (Iio_mem_nhds hx)

theorem hasDerivAt_abs_neg {x : ℝ} (hx : x < 0) :
#print axioms hasDerivAt_abs_neg
    HasDerivAt (|·|) (-1) x := (hasStrictDerivAt_abs_neg hx).hasDerivAt

theorem hasStrictDerivAt_abs_pos {x : ℝ} (hx : 0 < x) :
#print axioms hasStrictDerivAt_abs_pos
    HasStrictDerivAt (|·|) 1 x :=
  (hasStrictDerivAt_id x).congr_of_eventuallyEq <|
    EqOn.eventuallyEq_of_mem (fun _ hy ↦ (abs_of_pos (mem_Iio.1 hy)).symm) (Ioi_mem_nhds hx)

theorem hasDerivAt_abs_pos {x : ℝ} (hx : 0 < x) :
#print axioms hasDerivAt_abs_pos
    HasDerivAt (|·|) 1 x := (hasStrictDerivAt_abs_pos hx).hasDerivAt

theorem hasStrictDerivAt_abs {x : ℝ} (hx : x ≠ 0) :
#print axioms hasStrictDerivAt_abs
    HasStrictDerivAt (|·|) (SignType.sign x : ℝ) x := by
  obtain hx | hx := hx.lt_or_gt
  · simpa [hx] using hasStrictDerivAt_abs_neg hx
  · simpa [hx] using hasStrictDerivAt_abs_pos hx

theorem hasDerivAt_abs {x : ℝ} (hx : x ≠ 0) :
#print axioms hasDerivAt_abs
    HasDerivAt (|·|) (SignType.sign x : ℝ) x := (hasStrictDerivAt_abs hx).hasDerivAt

theorem HasStrictFDerivAt.abs_of_neg (hf : HasStrictFDerivAt f f' x)
#print axioms HasStrictFDerivAt.abs_of_neg
    (h₀ : f x < 0) : HasStrictFDerivAt (fun x ↦ |f x|) (-f') x := by
  convert (hasStrictDerivAt_abs_neg h₀).hasStrictFDerivAt.comp x hf using 1
  ext y
  simp

theorem HasFDerivAt.abs_of_neg (hf : HasFDerivAt f f' x)
#print axioms HasFDerivAt.abs_of_neg
    (h₀ : f x < 0) : HasFDerivAt (fun x ↦ |f x|) (-f') x := by
  convert (hasDerivAt_abs_neg h₀).hasFDerivAt.comp x hf using 1
  ext y
  simp

theorem HasStrictFDerivAt.abs_of_pos (hf : HasStrictFDerivAt f f' x)
#print axioms HasStrictFDerivAt.abs_of_pos
    (h₀ : 0 < f x) : HasStrictFDerivAt (fun x ↦ |f x|) f' x := by
  convert (hasStrictDerivAt_abs_pos h₀).hasStrictFDerivAt.comp x hf using 1
  ext y
  simp

theorem HasFDerivAt.abs_of_pos (hf : HasFDerivAt f f' x)
#print axioms HasFDerivAt.abs_of_pos
    (h₀ : 0 < f x) : HasFDerivAt (fun x ↦ |f x|) f' x := by
  convert (hasDerivAt_abs_pos h₀).hasFDerivAt.comp x hf using 1
  ext y
  simp

theorem HasStrictFDerivAt.abs (hf : HasStrictFDerivAt f f' x)
#print axioms HasStrictFDerivAt.abs
    (h₀ : f x ≠ 0) : HasStrictFDerivAt (fun x ↦ |f x|) ((SignType.sign (f x) : ℝ) • f') x := by
  convert (hasStrictDerivAt_abs h₀).hasStrictFDerivAt.comp x hf using 1
  ext y
  simp [mul_comm]

theorem HasFDerivAt.abs (hf : HasFDerivAt f f' x)
#print axioms HasFDerivAt.abs
    (h₀ : f x ≠ 0) : HasFDerivAt (fun x ↦ |f x|) ((SignType.sign (f x) : ℝ) • f') x := by
  convert (hasDerivAt_abs h₀).hasFDerivAt.comp x hf using 1
  ext y
  simp [mul_comm]

theorem hasDerivWithinAt_abs_neg (s : Set ℝ) {x : ℝ} (hx : x < 0) :
#print axioms hasDerivWithinAt_abs_neg
    HasDerivWithinAt (|·|) (-1) s x := (hasDerivAt_abs_neg hx).hasDerivWithinAt

theorem hasDerivWithinAt_abs_pos (s : Set ℝ) {x : ℝ} (hx : 0 < x) :
#print axioms hasDerivWithinAt_abs_pos
    HasDerivWithinAt (|·|) 1 s x := (hasDerivAt_abs_pos hx).hasDerivWithinAt

theorem hasDerivWithinAt_abs (s : Set ℝ) {x : ℝ} (hx : x ≠ 0) :
#print axioms hasDerivWithinAt_abs
    HasDerivWithinAt (|·|) (SignType.sign x : ℝ) s x := (hasDerivAt_abs hx).hasDerivWithinAt

theorem HasFDerivWithinAt.abs_of_neg (hf : HasFDerivWithinAt f f' s x)
#print axioms HasFDerivWithinAt.abs_of_neg
    (h₀ : f x < 0) : HasFDerivWithinAt (fun x ↦ |f x|) (-f') s x := by
  convert (hasDerivAt_abs_neg h₀).comp_hasFDerivWithinAt x hf using 1
  simp

theorem HasFDerivWithinAt.abs_of_pos (hf : HasFDerivWithinAt f f' s x)
#print axioms HasFDerivWithinAt.abs_of_pos
    (h₀ : 0 < f x) : HasFDerivWithinAt (fun x ↦ |f x|) f' s x := by
  convert (hasDerivAt_abs_pos h₀).comp_hasFDerivWithinAt x hf using 1
  simp

theorem HasFDerivWithinAt.abs (hf : HasFDerivWithinAt f f' s x)
#print axioms HasFDerivWithinAt.abs
    (h₀ : f x ≠ 0) : HasFDerivWithinAt (fun x ↦ |f x|) ((SignType.sign (f x) : ℝ) • f') s x :=
  (hasDerivAt_abs h₀).comp_hasFDerivWithinAt x hf

theorem differentiableAt_abs_neg {x : ℝ} (hx : x < 0) :
#print axioms differentiableAt_abs_neg
    DifferentiableAt ℝ (|·|) x := (hasDerivAt_abs_neg hx).differentiableAt

theorem differentiableAt_abs_pos {x : ℝ} (hx : 0 < x) :
#print axioms differentiableAt_abs_pos
    DifferentiableAt ℝ (|·|) x := (hasDerivAt_abs_pos hx).differentiableAt

theorem differentiableAt_abs {x : ℝ} (hx : x ≠ 0) :
#print axioms differentiableAt_abs
    DifferentiableAt ℝ (|·|) x := (hasDerivAt_abs hx).differentiableAt

theorem DifferentiableAt.abs_of_neg (hf : DifferentiableAt ℝ f x) (h₀ : f x < 0) :
#print axioms DifferentiableAt.abs_of_neg
    DifferentiableAt ℝ (fun x ↦ |f x|) x := (differentiableAt_abs_neg h₀).comp x hf

theorem DifferentiableAt.abs_of_pos (hf : DifferentiableAt ℝ f x) (h₀ : 0 < f x) :
#print axioms DifferentiableAt.abs_of_pos
    DifferentiableAt ℝ (fun x ↦ |f x|) x := (differentiableAt_abs_pos h₀).comp x hf

theorem DifferentiableAt.abs (hf : DifferentiableAt ℝ f x) (h₀ : f x ≠ 0) :
#print axioms DifferentiableAt.abs
    DifferentiableAt ℝ (fun x ↦ |f x|) x := (differentiableAt_abs h₀).comp x hf

theorem differentiableWithinAt_abs_neg (s : Set ℝ) {x : ℝ} (hx : x < 0) :
#print axioms differentiableWithinAt_abs_neg
    DifferentiableWithinAt ℝ (|·|) s x := (differentiableAt_abs_neg hx).differentiableWithinAt

theorem differentiableWithinAt_abs_pos (s : Set ℝ) {x : ℝ} (hx : 0 < x) :
#print axioms differentiableWithinAt_abs_pos
    DifferentiableWithinAt ℝ (|·|) s x := (differentiableAt_abs_pos hx).differentiableWithinAt

theorem differentiableWithinAt_abs (s : Set ℝ) {x : ℝ} (hx : x ≠ 0) :
#print axioms differentiableWithinAt_abs
    DifferentiableWithinAt ℝ (|·|) s x := (differentiableAt_abs hx).differentiableWithinAt

theorem DifferentiableWithinAt.abs_of_neg (hf : DifferentiableWithinAt ℝ f s x) (h₀ : f x < 0) :
#print axioms DifferentiableWithinAt.abs_of_neg
    DifferentiableWithinAt ℝ (fun x ↦ |f x|) s x :=
  (differentiableAt_abs_neg h₀).comp_differentiableWithinAt x hf

theorem DifferentiableWithinAt.abs_of_pos (hf : DifferentiableWithinAt ℝ f s x) (h₀ : 0 < f x) :
#print axioms DifferentiableWithinAt.abs_of_pos
    DifferentiableWithinAt ℝ (fun x ↦ |f x|) s x :=
  (differentiableAt_abs_pos h₀).comp_differentiableWithinAt x hf

theorem DifferentiableWithinAt.abs (hf : DifferentiableWithinAt ℝ f s x) (h₀ : f x ≠ 0) :
#print axioms DifferentiableWithinAt.abs
    DifferentiableWithinAt ℝ (fun x ↦ |f x|) s x :=
  (differentiableAt_abs h₀).comp_differentiableWithinAt x hf

theorem differentiableOn_abs {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) : DifferentiableOn ℝ (|·|) s :=
#print axioms differentiableOn_abs
  fun x hx ↦ differentiableWithinAt_abs s (hs x hx)

theorem DifferentiableOn.abs (hf : DifferentiableOn ℝ f s) (h₀ : ∀ x ∈ s, f x ≠ 0) :
#print axioms DifferentiableOn.abs
    DifferentiableOn ℝ (fun x ↦ |f x|) s :=
  fun x hx ↦ (hf x hx).abs (h₀ x hx)

theorem Differentiable.abs (hf : Differentiable ℝ f) (h₀ : ∀ x, f x ≠ 0) :
#print axioms Differentiable.abs
    Differentiable ℝ (fun x ↦ |f x|) := fun x ↦ (hf x).abs (h₀ x)

theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
#print axioms not_differentiableAt_abs_zero
  intro h
  have h₁ : deriv abs (0 : ℝ) = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ h ↦ abs_of_nonneg h) Set.self_mem_Ici
  have h₂ : deriv abs (0 : ℝ) = -1 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ h ↦ abs_of_nonpos h) Set.self_mem_Iic
  linarith

theorem deriv_abs_neg {x : ℝ} (hx : x < 0) : deriv (|·|) x = -1 := (hasDerivAt_abs_neg hx).deriv
#print axioms deriv_abs_neg

theorem deriv_abs_pos {x : ℝ} (hx : 0 < x) : deriv (|·|) x = 1 := (hasDerivAt_abs_pos hx).deriv
#print axioms deriv_abs_pos

theorem deriv_abs_zero : deriv (|·|) (0 : ℝ) = 0 :=
#print axioms deriv_abs_zero
  deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero

theorem deriv_abs (x : ℝ) : deriv (|·|) x = SignType.sign x := by
#print axioms deriv_abs
  obtain rfl | hx := eq_or_ne x 0
  · simpa using deriv_abs_zero
  · simpa [hx] using (hasDerivAt_abs hx).deriv

#print axioms contDiffAt_abs
#print axioms ContDiffAt.abs
#print axioms contDiffWithinAt_abs
#print axioms ContDiffWithinAt.abs
#print axioms contDiffOn_abs
#print axioms ContDiffOn.abs
#print axioms ContDiff.abs
#print axioms hasStrictDerivAt_abs_neg
#print axioms hasDerivAt_abs_neg
#print axioms hasStrictDerivAt_abs_pos
#print axioms hasDerivAt_abs_pos
#print axioms hasStrictDerivAt_abs
#print axioms hasDerivAt_abs
#print axioms HasStrictFDerivAt.abs_of_neg
#print axioms HasFDerivAt.abs_of_neg
#print axioms HasStrictFDerivAt.abs_of_pos
#print axioms HasFDerivAt.abs_of_pos
#print axioms HasStrictFDerivAt.abs
#print axioms HasFDerivAt.abs
#print axioms hasDerivWithinAt_abs_neg
#print axioms hasDerivWithinAt_abs_pos
#print axioms hasDerivWithinAt_abs
#print axioms HasFDerivWithinAt.abs_of_neg
#print axioms HasFDerivWithinAt.abs_of_pos
#print axioms HasFDerivWithinAt.abs
#print axioms differentiableAt_abs_neg
#print axioms differentiableAt_abs_pos
#print axioms differentiableAt_abs
#print axioms DifferentiableAt.abs_of_neg
#print axioms DifferentiableAt.abs_of_pos
#print axioms DifferentiableAt.abs
#print axioms differentiableWithinAt_abs_neg
#print axioms differentiableWithinAt_abs_pos
#print axioms differentiableWithinAt_abs
#print axioms DifferentiableWithinAt.abs_of_neg
#print axioms DifferentiableWithinAt.abs_of_pos
#print axioms DifferentiableWithinAt.abs
#print axioms differentiableOn_abs
#print axioms DifferentiableOn.abs
#print axioms Differentiable.abs
#print axioms not_differentiableAt_abs_zero
#print axioms deriv_abs_neg
#print axioms deriv_abs_pos
#print axioms deriv_abs_zero
#print axioms deriv_abs

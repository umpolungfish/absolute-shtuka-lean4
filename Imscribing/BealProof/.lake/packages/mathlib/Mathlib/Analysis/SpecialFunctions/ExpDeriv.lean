/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Complex and real exponential

In this file we prove that `Complex.exp` and `Real.exp` are analytic functions.

## Tags

exp, derivative
-/

public section

assert_not_exists IsConformalMap Conformal

noncomputable section

open Filter Asymptotics Set Function
open scoped Topology

/-! ## `Complex.exp` -/

section

open Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {z : ℂ} {x : E} {s : Set E}

/-- The function `Complex.exp` is complex analytic. -/
theorem analyticOnNhd_cexp : AnalyticOnNhd ℂ exp univ := by
#print axioms analyticOnNhd_cexp
  rw [Complex.exp_eq_exp_ℂ]
  exact fun x _ ↦ NormedSpace.exp_analytic x

/-- The function `Complex.exp` is complex analytic. -/
theorem analyticOn_cexp : AnalyticOn ℂ exp univ := analyticOnNhd_cexp.analyticOn
#print axioms analyticOn_cexp

/-- The function `Complex.exp` is complex analytic. -/
@[fun_prop]
theorem analyticAt_cexp : AnalyticAt ℂ exp z :=
#print axioms analyticAt_cexp
  analyticOnNhd_cexp z (mem_univ _)

/-- The function `Complex.exp` is complex analytic. -/
lemma analyticWithinAt_cexp {s : Set ℂ} {x : ℂ} :
#print axioms analyticWithinAt_cexp
    AnalyticWithinAt ℂ Complex.exp s x := by
  exact analyticAt_cexp.analyticWithinAt

/-- `exp ∘ f` is analytic -/
@[fun_prop]
theorem AnalyticAt.cexp (fa : AnalyticAt ℂ f x) : AnalyticAt ℂ (exp ∘ f) x :=
#print axioms AnalyticAt.cexp
  analyticAt_cexp.comp fa

/-- `exp ∘ f` is analytic -/
@[fun_prop]
theorem AnalyticAt.cexp' (fa : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun z ↦ exp (f z)) x :=
#print axioms AnalyticAt.cexp
  fa.cexp

theorem AnalyticWithinAt.cexp (fa : AnalyticWithinAt ℂ f s x) :
#print axioms AnalyticWithinAt.cexp
    AnalyticWithinAt ℂ (fun z ↦ exp (f z)) s x :=
  analyticAt_cexp.comp_analyticWithinAt fa

/-- `exp ∘ f` is analytic -/
theorem AnalyticOnNhd.cexp (fs : AnalyticOnNhd ℂ f s) : AnalyticOnNhd ℂ (fun z ↦ exp (f z)) s :=
#print axioms AnalyticOnNhd.cexp
  fun z n ↦ analyticAt_cexp.comp (fs z n)

theorem AnalyticOn.cexp (fs : AnalyticOn ℂ f s) : AnalyticOn ℂ (fun z ↦ exp (f z)) s :=
#print axioms AnalyticOn.cexp
  analyticOnNhd_cexp.comp_analyticOn fs (mapsTo_univ _ _)

end

namespace Complex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- The complex exponential is everywhere differentiable, with the derivative `exp x`. -/
theorem hasDerivAt_exp (x : ℂ) : HasDerivAt exp (exp x) x := by
#print axioms hasDerivAt_exp
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have : (1 : ℕ) < 2 := by simp
  refine (IsBigO.of_bound ‖exp x‖ ?_).trans_isLittleO (isLittleO_pow_id this)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one]
  simp only [Metric.mem_ball, dist_zero_right, norm_pow]
  exact fun z hz => exp_bound_sq x z hz.le

@[simp]
theorem differentiable_exp : Differentiable 𝕜 exp := fun x =>
#print axioms differentiable_exp
  (hasDerivAt_exp x).differentiableAt.restrictScalars 𝕜

@[simp]
theorem differentiableAt_exp {x : ℂ} : DifferentiableAt 𝕜 exp x :=
#print axioms differentiableAt_exp
  differentiable_exp x

@[simp]
theorem deriv_exp : deriv exp = exp :=
#print axioms deriv_exp
  funext fun x => (hasDerivAt_exp x).deriv

@[simp]
theorem iter_deriv_exp : ∀ n : ℕ, deriv^[n] exp = exp
#print axioms iter_deriv_exp
  | 0 => rfl
  | n + 1 => by rw [iterate_succ_apply, deriv_exp, iter_deriv_exp n]

@[fun_prop]
theorem contDiff_exp {n : WithTop ℕ∞} : ContDiff 𝕜 n exp :=
#print axioms contDiff_exp
  analyticOnNhd_cexp.restrictScalars.contDiff

theorem hasStrictDerivAt_exp (x : ℂ) : HasStrictDerivAt exp (exp x) x :=
#print axioms hasStrictDerivAt_exp
  contDiff_exp.contDiffAt.hasStrictDerivAt' (hasDerivAt_exp x) one_ne_zero

theorem hasStrictFDerivAt_exp_real (x : ℂ) : HasStrictFDerivAt exp (exp x • (1 : ℂ →L[ℝ] ℂ)) x :=
#print axioms hasStrictFDerivAt_exp_real
  (hasStrictDerivAt_exp x).complexToReal_fderiv

end Complex

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {f : 𝕜 → ℂ} {f' : ℂ} {x : 𝕜}
  {s : Set 𝕜}

theorem HasStrictDerivAt.cexp (hf : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.cexp
    HasStrictDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') x :=
  (Complex.hasStrictDerivAt_exp (f x)).comp x hf

theorem HasDerivAt.cexp (hf : HasDerivAt f f' x) :
#print axioms HasDerivAt.cexp
    HasDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') x :=
  (Complex.hasDerivAt_exp (f x)).comp x hf

theorem HasDerivWithinAt.cexp (hf : HasDerivWithinAt f f' s x) :
#print axioms HasDerivWithinAt.cexp
    HasDerivWithinAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') s x :=
  (Complex.hasDerivAt_exp (f x)).comp_hasDerivWithinAt x hf

theorem derivWithin_cexp (hf : DifferentiableWithinAt 𝕜 f s x) (hxs : UniqueDiffWithinAt 𝕜 s x) :
#print axioms derivWithin_cexp
    derivWithin (fun x => Complex.exp (f x)) s x = Complex.exp (f x) * derivWithin f s x :=
  hf.hasDerivWithinAt.cexp.derivWithin hxs

@[simp]
theorem deriv_cexp (hc : DifferentiableAt 𝕜 f x) :
#print axioms deriv_cexp
    deriv (fun x => Complex.exp (f x)) x = Complex.exp (f x) * deriv f x :=
  hc.hasDerivAt.cexp.deriv

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : E → ℂ} {f' : E →L[𝕜] ℂ} {x : E} {s : Set E}

theorem HasStrictFDerivAt.cexp (hf : HasStrictFDerivAt f f' x) :
#print axioms HasStrictFDerivAt.cexp
    HasStrictFDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) • f') x :=
  (Complex.hasStrictDerivAt_exp (f x)).comp_hasStrictFDerivAt x hf

theorem HasFDerivWithinAt.cexp (hf : HasFDerivWithinAt f f' s x) :
#print axioms HasFDerivWithinAt.cexp
    HasFDerivWithinAt (fun x => Complex.exp (f x)) (Complex.exp (f x) • f') s x :=
  (Complex.hasDerivAt_exp (f x)).comp_hasFDerivWithinAt x hf

theorem HasFDerivAt.cexp (hf : HasFDerivAt f f' x) :
#print axioms HasFDerivAt.cexp
    HasFDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) • f') x :=
  hasFDerivWithinAt_univ.1 <| hf.hasFDerivWithinAt.cexp

theorem DifferentiableWithinAt.cexp (hf : DifferentiableWithinAt 𝕜 f s x) :
#print axioms DifferentiableWithinAt.cexp
    DifferentiableWithinAt 𝕜 (fun x => Complex.exp (f x)) s x :=
  hf.hasFDerivWithinAt.cexp.differentiableWithinAt

@[simp, fun_prop]
theorem DifferentiableAt.cexp (hc : DifferentiableAt 𝕜 f x) :
#print axioms DifferentiableAt.cexp
    DifferentiableAt 𝕜 (fun x => Complex.exp (f x)) x :=
  hc.hasFDerivAt.cexp.differentiableAt

theorem DifferentiableOn.cexp (hc : DifferentiableOn 𝕜 f s) :
#print axioms DifferentiableOn.cexp
    DifferentiableOn 𝕜 (fun x => Complex.exp (f x)) s := fun x h => (hc x h).cexp

@[simp, fun_prop]
theorem Differentiable.cexp (hc : Differentiable 𝕜 f) :
#print axioms Differentiable.cexp
    Differentiable 𝕜 fun x => Complex.exp (f x) := fun x => (hc x).cexp

@[fun_prop]
theorem ContDiff.cexp {n} (h : ContDiff 𝕜 n f) : ContDiff 𝕜 n fun x => Complex.exp (f x) :=
#print axioms ContDiff.cexp
  Complex.contDiff_exp.comp h

@[fun_prop]
theorem ContDiffAt.cexp {n} (hf : ContDiffAt 𝕜 n f x) :
#print axioms ContDiffAt.cexp
    ContDiffAt 𝕜 n (fun x => Complex.exp (f x)) x :=
  Complex.contDiff_exp.contDiffAt.comp x hf

@[fun_prop]
theorem ContDiffOn.cexp {n} (hf : ContDiffOn 𝕜 n f s) :
#print axioms ContDiffOn.cexp
    ContDiffOn 𝕜 n (fun x => Complex.exp (f x)) s :=
  Complex.contDiff_exp.comp_contDiffOn hf

@[fun_prop]
theorem ContDiffWithinAt.cexp {n} (hf : ContDiffWithinAt 𝕜 n f s x) :
#print axioms ContDiffWithinAt.cexp
    ContDiffWithinAt 𝕜 n (fun x => Complex.exp (f x)) s x :=
  Complex.contDiff_exp.contDiffAt.comp_contDiffWithinAt x hf

end

open Complex in
@[simp]
theorem iteratedDeriv_cexp_const_mul (n : ℕ) (c : ℂ) :
#print axioms iteratedDeriv_cexp_const_mul
    (iteratedDeriv n fun s : ℂ => exp (c * s)) = fun s => c ^ n * exp (c * s) := by
  rw [iteratedDeriv_comp_const_mul contDiff_exp, iteratedDeriv_eq_iterate, iter_deriv_exp]

/-! ## `Real.exp` -/

section

open Real

variable {x : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}

/-- The function `Real.exp` is real analytic. -/
theorem analyticOnNhd_rexp : AnalyticOnNhd ℝ exp univ := by
#print axioms analyticOnNhd_rexp
  rw [Real.exp_eq_exp_ℝ]
  exact fun x _ ↦ NormedSpace.exp_analytic x

/-- The function `Real.exp` is real analytic. -/
theorem analyticOn_rexp : AnalyticOn ℝ exp univ := analyticOnNhd_rexp.analyticOn
#print axioms analyticOn_rexp

/-- The function `Real.exp` is real analytic. -/
@[fun_prop]
theorem analyticAt_rexp : AnalyticAt ℝ exp x :=
#print axioms analyticAt_rexp
  analyticOnNhd_rexp x (mem_univ _)

/-- The function `Real.exp` is real analytic. -/
lemma analyticWithinAt_rexp {s : Set ℝ} : AnalyticWithinAt ℝ Real.exp s x :=
#print axioms analyticWithinAt_rexp
  analyticAt_rexp.analyticWithinAt

/-- `exp ∘ f` is analytic -/
@[fun_prop]
theorem AnalyticAt.rexp {x : E} (fa : AnalyticAt ℝ f x) : AnalyticAt ℝ (exp ∘ f) x :=
#print axioms AnalyticAt.rexp
  analyticAt_rexp.comp fa

/-- `exp ∘ f` is analytic -/
@[fun_prop]
theorem AnalyticAt.rexp' {x : E} (fa : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun z ↦ exp (f z)) x :=
#print axioms AnalyticAt.rexp
  fa.rexp

theorem AnalyticWithinAt.rexp {x : E} (fa : AnalyticWithinAt ℝ f s x) :
#print axioms AnalyticWithinAt.rexp
    AnalyticWithinAt ℝ (fun z ↦ exp (f z)) s x :=
  analyticAt_rexp.comp_analyticWithinAt fa

/-- `exp ∘ f` is analytic -/
theorem AnalyticOnNhd.rexp {s : Set E} (fs : AnalyticOnNhd ℝ f s) :
#print axioms AnalyticOnNhd.rexp
    AnalyticOnNhd ℝ (fun z ↦ exp (f z)) s :=
  fun z n ↦ analyticAt_rexp.comp (fs z n)

theorem AnalyticOn.rexp (fs : AnalyticOn ℝ f s) : AnalyticOn ℝ (fun z ↦ exp (f z)) s :=
#print axioms AnalyticOn.rexp
  analyticOnNhd_rexp.comp_analyticOn fs (mapsTo_univ _ _)

end

namespace Real

theorem hasStrictDerivAt_exp (x : ℝ) : HasStrictDerivAt exp (exp x) x :=
#print axioms hasStrictDerivAt_exp
  (Complex.hasStrictDerivAt_exp x).real_of_complex

theorem hasDerivAt_exp (x : ℝ) : HasDerivAt exp (exp x) x :=
#print axioms hasDerivAt_exp
  (Complex.hasDerivAt_exp x).real_of_complex

@[fun_prop]
theorem contDiff_exp {n : WithTop ℕ∞} : ContDiff ℝ n exp :=
#print axioms contDiff_exp
  Complex.contDiff_exp.real_of_complex

@[simp]
theorem differentiable_exp : Differentiable ℝ exp := fun x => (hasDerivAt_exp x).differentiableAt
#print axioms differentiable_exp

@[simp]
theorem differentiableAt_exp {x : ℝ} : DifferentiableAt ℝ exp x :=
#print axioms differentiableAt_exp
  differentiable_exp x

@[simp]
theorem deriv_exp : deriv exp = exp :=
#print axioms deriv_exp
  funext fun x => (hasDerivAt_exp x).deriv

@[simp]
theorem iter_deriv_exp : ∀ n : ℕ, deriv^[n] exp = exp
#print axioms iter_deriv_exp
  | 0 => rfl
  | n + 1 => by rw [iterate_succ_apply, deriv_exp, iter_deriv_exp n]

end Real

section

/-! Register lemmas for the derivatives of the composition of `Real.exp` with a differentiable
function, for standalone use and use with `simp`. -/


variable {f : ℝ → ℝ} {f' x : ℝ} {s : Set ℝ}

theorem HasStrictDerivAt.exp (hf : HasStrictDerivAt f f' x) :
#print axioms HasStrictDerivAt.exp
    HasStrictDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') x :=
  (Real.hasStrictDerivAt_exp (f x)).comp x hf

theorem HasDerivAt.exp (hf : HasDerivAt f f' x) :
#print axioms HasDerivAt.exp
    HasDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') x :=
  (Real.hasDerivAt_exp (f x)).comp x hf

theorem HasDerivWithinAt.exp (hf : HasDerivWithinAt f f' s x) :
#print axioms HasDerivWithinAt.exp
    HasDerivWithinAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') s x :=
  (Real.hasDerivAt_exp (f x)).comp_hasDerivWithinAt x hf

theorem derivWithin_exp (hf : DifferentiableWithinAt ℝ f s x) (hxs : UniqueDiffWithinAt ℝ s x) :
#print axioms derivWithin_exp
    derivWithin (fun x => Real.exp (f x)) s x = Real.exp (f x) * derivWithin f s x :=
  hf.hasDerivWithinAt.exp.derivWithin hxs

@[simp]
theorem deriv_exp (hc : DifferentiableAt ℝ f x) :
#print axioms deriv_exp
    deriv (fun x => Real.exp (f x)) x = Real.exp (f x) * deriv f x :=
  hc.hasDerivAt.exp.deriv

end

section

/-! Register lemmas for the derivatives of the composition of `Real.exp` with a differentiable
function, for standalone use and use with `simp`. -/


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {f' : StrongDual ℝ E}
  {x : E} {s : Set E}

@[fun_prop]
theorem ContDiff.exp {n} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun x => Real.exp (f x) :=
#print axioms ContDiff.exp
  Real.contDiff_exp.comp hf

@[fun_prop]
theorem ContDiffAt.exp {n} (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun x => Real.exp (f x)) x :=
#print axioms ContDiffAt.exp
  Real.contDiff_exp.contDiffAt.comp x hf

@[fun_prop]
theorem ContDiffOn.exp {n} (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun x => Real.exp (f x)) s :=
#print axioms ContDiffOn.exp
  Real.contDiff_exp.comp_contDiffOn hf

@[fun_prop]
theorem ContDiffWithinAt.exp {n} (hf : ContDiffWithinAt ℝ n f s x) :
#print axioms ContDiffWithinAt.exp
    ContDiffWithinAt ℝ n (fun x => Real.exp (f x)) s x :=
  Real.contDiff_exp.contDiffAt.comp_contDiffWithinAt x hf

theorem HasFDerivWithinAt.exp (hf : HasFDerivWithinAt f f' s x) :
#print axioms HasFDerivWithinAt.exp
    HasFDerivWithinAt (fun x => Real.exp (f x)) (Real.exp (f x) • f') s x :=
  (Real.hasDerivAt_exp (f x)).comp_hasFDerivWithinAt x hf

theorem HasFDerivAt.exp (hf : HasFDerivAt f f' x) :
#print axioms HasFDerivAt.exp
    HasFDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) • f') x :=
  (Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf

theorem HasStrictFDerivAt.exp (hf : HasStrictFDerivAt f f' x) :
#print axioms HasStrictFDerivAt.exp
    HasStrictFDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) • f') x :=
  (Real.hasStrictDerivAt_exp (f x)).comp_hasStrictFDerivAt x hf

theorem DifferentiableWithinAt.exp (hf : DifferentiableWithinAt ℝ f s x) :
#print axioms DifferentiableWithinAt.exp
    DifferentiableWithinAt ℝ (fun x => Real.exp (f x)) s x :=
  hf.hasFDerivWithinAt.exp.differentiableWithinAt

@[simp, fun_prop]
theorem DifferentiableAt.exp (hc : DifferentiableAt ℝ f x) :
#print axioms DifferentiableAt.exp
    DifferentiableAt ℝ (fun x => Real.exp (f x)) x :=
  hc.hasFDerivAt.exp.differentiableAt

@[fun_prop]
theorem DifferentiableOn.exp (hc : DifferentiableOn ℝ f s) :
#print axioms DifferentiableOn.exp
    DifferentiableOn ℝ (fun x => Real.exp (f x)) s := fun x h => (hc x h).exp

@[simp, fun_prop]
theorem Differentiable.exp (hc : Differentiable ℝ f) : Differentiable ℝ fun x => Real.exp (f x) :=
#print axioms Differentiable.exp
  fun x => (hc x).exp

theorem fderivWithin_exp (hf : DifferentiableWithinAt ℝ f s x) (hxs : UniqueDiffWithinAt ℝ s x) :
#print axioms fderivWithin_exp
    fderivWithin ℝ (fun x => Real.exp (f x)) s x = Real.exp (f x) • fderivWithin ℝ f s x :=
  hf.hasFDerivWithinAt.exp.fderivWithin hxs

@[simp]
theorem fderiv_exp (hc : DifferentiableAt ℝ f x) :
#print axioms fderiv_exp
    fderiv ℝ (fun x => Real.exp (f x)) x = Real.exp (f x) • fderiv ℝ f x :=
  hc.hasFDerivAt.exp.fderiv

end

open Real in
@[simp]
theorem iteratedDeriv_exp_const_mul (n : ℕ) (c : ℝ) :
#print axioms iteratedDeriv_exp_const_mul
    (iteratedDeriv n fun s => exp (c * s)) = fun s => c ^ n * exp (c * s) := by
  rw [iteratedDeriv_comp_const_mul contDiff_exp, iteratedDeriv_eq_iterate, iter_deriv_exp]

#print axioms analyticOnNhd_cexp
#print axioms analyticOn_cexp
#print axioms analyticAt_cexp
#print axioms analyticWithinAt_cexp
#print axioms AnalyticAt.cexp
#print axioms AnalyticAt.cexp'
#print axioms AnalyticWithinAt.cexp
#print axioms AnalyticOnNhd.cexp
#print axioms AnalyticOn.cexp
#print axioms hasDerivAt_exp
#print axioms differentiable_exp
#print axioms differentiableAt_exp
#print axioms deriv_exp
#print axioms iter_deriv_exp
#print axioms contDiff_exp
#print axioms hasStrictDerivAt_exp
#print axioms hasStrictFDerivAt_exp_real
#print axioms HasStrictDerivAt.cexp
#print axioms HasDerivAt.cexp
#print axioms HasDerivWithinAt.cexp
#print axioms derivWithin_cexp
#print axioms deriv_cexp
#print axioms HasStrictFDerivAt.cexp
#print axioms HasFDerivWithinAt.cexp
#print axioms HasFDerivAt.cexp
#print axioms DifferentiableWithinAt.cexp
#print axioms DifferentiableAt.cexp
#print axioms DifferentiableOn.cexp
#print axioms Differentiable.cexp
#print axioms ContDiff.cexp
#print axioms ContDiffAt.cexp
#print axioms ContDiffOn.cexp
#print axioms ContDiffWithinAt.cexp
#print axioms iteratedDeriv_cexp_const_mul
#print axioms analyticOnNhd_rexp
#print axioms analyticOn_rexp
#print axioms analyticAt_rexp
#print axioms analyticWithinAt_rexp
#print axioms AnalyticAt.rexp
#print axioms AnalyticAt.rexp'
#print axioms AnalyticWithinAt.rexp
#print axioms AnalyticOnNhd.rexp
#print axioms AnalyticOn.rexp
#print axioms hasStrictDerivAt_exp
#print axioms hasDerivAt_exp
#print axioms contDiff_exp
#print axioms differentiable_exp
#print axioms differentiableAt_exp
#print axioms deriv_exp
#print axioms iter_deriv_exp
#print axioms HasStrictDerivAt.exp
#print axioms HasDerivAt.exp
#print axioms HasDerivWithinAt.exp
#print axioms derivWithin_exp
#print axioms deriv_exp
#print axioms ContDiff.exp
#print axioms ContDiffAt.exp
#print axioms ContDiffOn.exp
#print axioms ContDiffWithinAt.exp
#print axioms HasFDerivWithinAt.exp
#print axioms HasFDerivAt.exp
#print axioms HasStrictFDerivAt.exp
#print axioms DifferentiableWithinAt.exp
#print axioms DifferentiableAt.exp
#print axioms DifferentiableOn.exp
#print axioms Differentiable.exp
#print axioms fderivWithin_exp
#print axioms fderiv_exp
#print axioms iteratedDeriv_exp_const_mul

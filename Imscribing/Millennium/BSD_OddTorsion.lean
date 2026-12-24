import Imscribing.Millennium.BSD_ThreeTorsion
import Mathlib.Algebra.DualNumber

open Polynomial TrivSqZeroExt
open scoped DualNumber Classical
open WeierstrassCurve
open Imscribing.Millennium.BSDDivisionEval
open Imscribing.Millennium.BSDResolution
open Imscribing.Millennium.BSDThreeTorsion

/- Odd-prime torsion counting: separability of `preΨ_ℓ` for primes `ℓ ≥ 5`
    via the dual-number tangent argument, and `#E[ℓ] = ℓ²` on the short model,
    transported to general Weierstrass curves and mod-`p` fibers. -/
namespace Imscribing.Millennium.BSDOddTorsion

variable {R : Type*} [CommRing R] {a b : R}

/-- Core identity: line through two curve points, third point on curve,
    given the auxiliary coefficient `p = 0`. -/
lemma curve_add_of_p_eq_zero {x₁ y₁ x₂ y₂ lam : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (h₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hslope : lam * (x₂ - x₁) = y₂ - y₁)
    (hp : a - 2 * lam * (y₁ - lam * x₁) -
        (x₁ * x₂ + x₁ * (lam ^ 2 - x₁ - x₂) + x₂ * (lam ^ 2 - x₁ - x₂)) = 0) :
    (lam * (x₁ - (lam ^ 2 - x₁ - x₂)) - y₁) ^ 2 =
      (lam ^ 2 - x₁ - x₂) ^ 3 + a * (lam ^ 2 - x₁ - x₂) + b := by
  set ν : R := y₁ - lam * x₁ with hν
  set x₃ : R := lam ^ 2 - x₁ - x₂ with hx₃
  have hy₁ : y₁ = lam * x₁ + ν := by simp [hν]
  have hy₂ : y₂ = lam * x₂ + ν := by
    have : lam * x₂ + ν = y₁ + lam * (x₂ - x₁) := by simp [hν]; ring
    rw [this, hslope]; ring
  set p : R := a - 2 * lam * ν - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) with hpdef
  set q : R := b - ν ^ 2 + x₁ * x₂ * x₃ with hqdef
  have hp' : p = 0 := hp
  have hid : ∀ X : R, (X ^ 3 + a * X + b) - (lam * X + ν) ^ 2 =
      (X - x₁) * (X - x₂) * (X - x₃) + p * X + q := by
    intro X
    simp only [hpdef, hqdef, hx₃]
    ring
  have hpx₁ : p * x₁ + q = 0 := by
    have h := hid x₁
    rw [hy₁] at h₁
    have hz : (x₁ - x₁) * (x₁ - x₂) * (x₁ - x₃) = 0 := by ring
    rw [hz] at h
    have : (x₁ ^ 3 + a * x₁ + b) - (lam * x₁ + ν) ^ 2 = 0 := by rw [← h₁]; ring
    rw [this] at h
    simpa using h.symm
  have hpx₂ : p * x₂ + q = 0 := by
    have h := hid x₂
    rw [hy₂] at h₂
    have hz : (x₂ - x₁) * (x₂ - x₂) * (x₂ - x₃) = 0 := by ring
    rw [hz] at h
    have : (x₂ ^ 3 + a * x₂ + b) - (lam * x₂ + ν) ^ 2 = 0 := by rw [← h₂]; ring
    rw [this] at h
    simpa using h.symm
  have hq : q = 0 := by rw [hp'] at hpx₂; simpa using hpx₂
  have h3 := hid x₃
  rw [hp', hq] at h3
  simp at h3
  have hy₃ : lam * (x₁ - x₃) - y₁ = -(lam * x₃ + ν) := by
    rw [hy₁]; ring
  rw [hy₃, neg_sq]
  exact (sub_eq_zero.mp h3).symm

/-- The auxiliary coefficient `p` satisfies `p * (x₁ - x₂) = 0` from the two
    curve equations and the slope relation. -/
lemma aux_p_mul_sub_eq_zero {x₁ y₁ x₂ y₂ lam : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (h₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hslope : lam * (x₂ - x₁) = y₂ - y₁) :
    (a - 2 * lam * (y₁ - lam * x₁) -
      (x₁ * x₂ + x₁ * (lam ^ 2 - x₁ - x₂) + x₂ * (lam ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by
  set ν : R := y₁ - lam * x₁ with hν
  set x₃ : R := lam ^ 2 - x₁ - x₂ with hx₃
  have hy₁ : y₁ = lam * x₁ + ν := by simp [hν]
  have hy₂ : y₂ = lam * x₂ + ν := by
    have : lam * x₂ + ν = y₁ + lam * (x₂ - x₁) := by simp [hν]; ring
    rw [this, hslope]; ring
  set p : R := a - 2 * lam * ν - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) with hpdef
  set q : R := b - ν ^ 2 + x₁ * x₂ * x₃ with hqdef
  have hid : ∀ X : R, (X ^ 3 + a * X + b) - (lam * X + ν) ^ 2 =
      (X - x₁) * (X - x₂) * (X - x₃) + p * X + q := by
    intro X
    simp only [hpdef, hqdef, hx₃]
    ring
  have hpx₁ : p * x₁ + q = 0 := by
    have h := hid x₁
    rw [hy₁] at h₁
    have hz : (x₁ - x₁) * (x₁ - x₂) * (x₁ - x₃) = 0 := by ring
    rw [hz] at h
    have : (x₁ ^ 3 + a * x₁ + b) - (lam * x₁ + ν) ^ 2 = 0 := by rw [← h₁]; ring
    rw [this] at h
    simpa using h.symm
  have hpx₂ : p * x₂ + q = 0 := by
    have h := hid x₂
    rw [hy₂] at h₂
    have hz : (x₂ - x₁) * (x₂ - x₂) * (x₂ - x₃) = 0 := by ring
    rw [hz] at h
    have : (x₂ ^ 3 + a * x₂ + b) - (lam * x₂ + ν) ^ 2 = 0 := by rw [← h₂]; ring
    rw [this] at h
    simpa using h.symm
  have : p * (x₁ - x₂) = (p * x₁ + q) - (p * x₂ + q) := by ring
  rw [this, hpx₁, hpx₂]
  simp

/-- Chord form: if `x₂ - x₁` has an inverse in `R`, the third point is on the curve. -/
lemma curve_add_chord {x₁ y₁ x₂ y₂ lam u : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (h₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hslope : lam * (x₂ - x₁) = y₂ - y₁) (hu : (x₂ - x₁) * u = 1) :
    (lam * (x₁ - (lam ^ 2 - x₁ - x₂)) - y₁) ^ 2 =
      (lam ^ 2 - x₁ - x₂) ^ 3 + a * (lam ^ 2 - x₁ - x₂) + b := by
  have hpmul := aux_p_mul_sub_eq_zero h₁ h₂ hslope
  have hp0 : (a - 2 * lam * (y₁ - lam * x₁) -
      (x₁ * x₂ + x₁ * (lam ^ 2 - x₁ - x₂) + x₂ * (lam ^ 2 - x₁ - x₂))) * (x₂ - x₁) = 0 := by
    linear_combination -hpmul
  have hp : a - 2 * lam * (y₁ - lam * x₁) -
      (x₁ * x₂ + x₁ * (lam ^ 2 - x₁ - x₂) + x₂ * (lam ^ 2 - x₁ - x₂)) = 0 := by
    calc _ = (a - 2 * lam * (y₁ - lam * x₁) -
          (x₁ * x₂ + x₁ * (lam ^ 2 - x₁ - x₂) + x₂ * (lam ^ 2 - x₁ - x₂))) *
          ((x₂ - x₁) * u) := by rw [hu]; ring
      _ = 0 := by rw [← mul_assoc, hp0]; simp
  exact curve_add_of_p_eq_zero h₁ h₂ hslope hp

/-- Tangent form: doubling via the tangent slope stays on the curve. -/
lemma curve_add_tangent {x₁ y₁ lam : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b)
    (htan : lam * (2 * y₁) = 3 * x₁ ^ 2 + a) :
    (lam * (x₁ - (lam ^ 2 - x₁ - x₁)) - y₁) ^ 2 =
      (lam ^ 2 - x₁ - x₁) ^ 3 + a * (lam ^ 2 - x₁ - x₁) + b := by
  have hslope : lam * (x₁ - x₁) = y₁ - y₁ := by ring
  have hp : a - 2 * lam * (y₁ - lam * x₁) -
      (x₁ * x₁ + x₁ * (lam ^ 2 - x₁ - x₁) + x₁ * (lam ^ 2 - x₁ - x₁)) = 0 := by
    linear_combination -htan
  exact curve_add_of_p_eq_zero h₁ h₁ hslope hp

/-- Subtraction consistency: `(P + Q) - P = Q` for the explicit chord/tangent
    formulas, given that `x₃ - x₁` has an inverse `u` in `R`. Here `P = (x₁,y₁)`,
    `Q = (xq,yq)`, `lam` is the slope of the line through `P` and `Q`
    (for the tangent case `Q = P`), and the sum point is
    `(lam²-x₁-xq, lam*(x₁-x₃)-y₁)`. -/
lemma curve_sub_consistency {x₁ y₁ xq yq lam u : R}
    (hslope : lam * (xq - x₁) = yq - y₁)
    (hu : ((lam ^ 2 - x₁ - xq) - x₁) * u = 1) :
    let x₃ := lam ^ 2 - x₁ - xq
    let y₃ := lam * (x₁ - x₃) - y₁
    let lam2 := (y₃ + y₁) * u
    (lam2 ^ 2 - x₃ - x₁ = xq ∧ lam2 * (x₃ - (lam2 ^ 2 - x₃ - x₁)) - y₃ = yq) := by
  intro x₃ y₃ lam2
  have hlam2 : lam2 * (x₃ - x₁) = y₃ + y₁ := by
    calc lam2 * (x₃ - x₁) = (y₃ + y₁) * ((x₃ - x₁) * u) := by ring
      _ = y₃ + y₁ := by rw [hu]; ring
  have hneg : (-lam) * (x₃ - x₁) = y₃ + y₁ := by
    simp only [y₃]
    ring
  have hlam2eq : lam2 = -lam := by
    calc lam2 = (lam2 * (x₃ - x₁)) * u := by rw [mul_assoc, hu, mul_one]
      _ = ((-lam) * (x₃ - x₁)) * u := by rw [hlam2, hneg]
      _ = -lam := by rw [mul_assoc, hu]; ring
  have hx2 : lam2 ^ 2 - x₃ - x₁ = xq := by
    rw [hlam2eq]
    simp only [x₃]
    ring
  refine ⟨hx2, ?_⟩
  rw [hx2, hlam2eq]
  simp only [y₃]
  linear_combination hslope

section DualSetup

variable {K : Type*} [Field K] {a b x0 y0 : K}

lemma aeval_eps_dn (P : K[X]) (x : K) :
    aeval (inl x + DualNumber.eps : K[ε]) P =
      inl (P.eval x) + inr (P.derivative.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, eval_add, inl_add, inr_add]
    abel
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    apply TrivSqZeroExt.ext
    · simp only [map_mul, map_pow, aeval_C, aeval_X, TrivSqZeroExt.algebraMap_eq_inl',
        Algebra.algebraMap_self, RingHom.id_apply, fst_mul, fst_pow, fst_inl, fst_add, fst_inr,
        eval_mul, eval_C, eval_pow, eval_X, DualNumber.fst_eps, add_zero]
    · simp only [map_mul, map_pow, aeval_C, aeval_X, TrivSqZeroExt.algebraMap_eq_inl',
        Algebra.algebraMap_self, RingHom.id_apply, snd_mul, snd_pow, snd_inl, snd_add, snd_inr,
        fst_mul, fst_pow, fst_inl, fst_add, derivative_mul, derivative_C, derivative_pow,
        derivative_X, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_zero, eval_X,
        DualNumber.fst_eps, DualNumber.snd_eps, Nat.pred_eq_sub_one, smul_eq_mul,
        nsmul_eq_mul, op_smul_eq_smul]
      ring

/-- The dual-number `x`-coordinate `x₀ + ε`. -/
noncomputable def xS (x0 : K) : K[ε] := inl x0 + DualNumber.eps

/-- The dual-number `y`-coordinate on the curve above `xS`. -/
noncomputable def yS (a x0 y0 : K) : K[ε] :=
  inl y0 + inr ((3 * x0 ^ 2 + a) / (2 * y0))

lemma xS_fst : (xS x0).fst = x0 := by simp [xS]
lemma xS_snd : (xS x0).snd = 1 := by simp [xS]

lemma yS_fst : (yS a x0 y0).fst = y0 := by simp [yS]
lemma yS_snd : (yS a x0 y0).snd = (3 * x0 ^ 2 + a) / (2 * y0) := by simp [yS]

lemma yS_sq (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := by
  have hy0 : y0 ≠ 0 := (mul_ne_zero_iff.mp h2y).2
  apply TrivSqZeroExt.ext
  · simp only [pow_two, TrivSqZeroExt.fst_mul, yS_fst, xS_fst, TrivSqZeroExt.fst_pow,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl]
    linear_combination heq
  · simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, yS_fst, yS_snd, xS_fst,
      xS_snd, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_pow,
      TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul,
      show (3 : ℕ).pred = 2 from rfl]
    have ht : (2 : K) * y0 * ((3 * x0 ^ 2 + a) / (2 * y0)) = 3 * x0 ^ 2 + a := by
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ h2y
    linear_combination ht

lemma aeval_xS_fst (P : K[X]) : (aeval (xS x0) P).fst = P.eval x0 := by
  rw [xS, aeval_eps_dn]
  simp

lemma aeval_xS_snd (P : K[X]) : (aeval (xS x0) P).snd = P.derivative.eval x0 := by
  rw [xS, aeval_eps_dn]
  simp

/-- `Ψ₂Sq` evaluated at `xS` equals `4 yS²`. -/
lemma aeval_Ψ₂Sq (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    aeval (xS x0) ((shortCurve a b).Ψ₂Sq) = 4 * (yS a x0 y0) ^ 2 := by
  have hderiv : ((shortCurve a b).Ψ₂Sq).derivative.eval x0 = 12 * x0 ^ 2 + 4 * a := by
    simp [WeierstrassCurve.Ψ₂Sq, shortCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  have h4fst : (4 : K[ε]).fst = 4 := by
    have h : ((4 : ℕ) : K[ε]) = 4 := by rw [Nat.cast_ofNat]
    rw [← h, TrivSqZeroExt.fst_natCast]
    norm_num
  have h4snd : (4 : K[ε]).snd = 0 := by
    have h : ((4 : ℕ) : K[ε]) = 4 := by rw [Nat.cast_ofNat]
    rw [← h, TrivSqZeroExt.snd_natCast]
  apply TrivSqZeroExt.ext
  · rw [aeval_xS_fst, shortCurve_Ψ₂Sq_eval]
    simp only [pow_two, TrivSqZeroExt.fst_mul, h4fst, yS_fst]
    linear_combination -4 * heq
  · rw [aeval_xS_snd, hderiv]
    simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, yS_fst, yS_snd,
      h4fst, h4snd, smul_eq_mul, op_smul_eq_smul]
    have ht : (2 : K) * y0 * ((3 * x0 ^ 2 + a) / (2 * y0)) = 3 * x0 ^ 2 + a := by
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ h2y
    linear_combination -4 * ht

/-- The EDS over `K[ε]` at the dual-number point. -/
noncomputable def WS (a b x0 y0 : K) (j : ℤ) : K[ε] :=
  normEDS (2 * yS a x0 y0) (aeval (xS x0) ((shortCurve a b).Ψ₃))
    (aeval (xS x0) ((shortCurve a b).preΨ₄)) j

/-- `preΨ` evaluated at `xS`. -/
noncomputable def preS (a b x0 : K) (j : ℤ) : K[ε] :=
  aeval (xS x0) ((shortCurve a b).preΨ j)

lemma WS_eq_preS (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) (j : ℤ) :
    WS a b x0 y0 j = preS a b x0 j * (if Even j then 2 * yS a x0 y0 else 1) := by
  have h4 : (2 * yS a x0 y0) ^ 4 = aeval (xS x0) ((shortCurve a b).Ψ₂Sq ^ 2) := by
    rw [map_pow, aeval_Ψ₂Sq heq h2y]
    ring
  have hpre : preNormEDS ((2 * yS a x0 y0) ^ 4) (aeval (xS x0) ((shortCurve a b).Ψ₃))
        (aeval (xS x0) ((shortCurve a b).preΨ₄)) j = preS a b x0 j := by
    rw [h4]
    have h := map_preNormEDS (f := (aeval (xS x0)).toRingHom)
      (b := (shortCurve a b).Ψ₂Sq ^ 2) (c := (shortCurve a b).Ψ₃)
      (d := (shortCurve a b).preΨ₄) j
    exact h.symm
  unfold WS normEDS
  rw [hpre]

lemma preS_sq_ΨSqS (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) (j : ℤ) :
    aeval (xS x0) ((shortCurve a b).ΨSq j) = (WS a b x0 y0 j) ^ 2 := by
  by_cases hj : Even j
  · have hΨSq : (shortCurve a b).ΨSq j =
        (shortCurve a b).preΨ j ^ 2 * (shortCurve a b).Ψ₂Sq := by
      simp [WeierstrassCurve.ΨSq, hj]
    rw [hΨSq, WS_eq_preS heq h2y j]
    simp only [map_mul, map_pow, hj, if_true]
    rw [aeval_Ψ₂Sq heq h2y]
    simp [preS, mul_pow]
    ring
  · have hΨSq : (shortCurve a b).ΨSq j = (shortCurve a b).preΨ j ^ 2 := by
      simp [WeierstrassCurve.ΨSq, hj]
    rw [hΨSq, WS_eq_preS heq h2y j]
    simp only [map_pow, hj, if_false]
    simp [preS]

lemma ΦS_eq (j : ℤ) :
    aeval (xS x0) ((shortCurve a b).Φ j) =
      xS x0 * aeval (xS x0) ((shortCurve a b).ΨSq j) -
        preS a b x0 (j + 1) * preS a b x0 (j - 1) *
          (if Even j then 1 else aeval (xS x0) ((shortCurve a b).Ψ₂Sq)) := by
  have hΦ : (shortCurve a b).Φ j =
      X * (shortCurve a b).ΨSq j - (shortCurve a b).preΨ (j + 1) * (shortCurve a b).preΨ (j - 1) *
        (if Even j then 1 else (shortCurve a b).Ψ₂Sq) := rfl
  rw [hΦ]
  by_cases hj : Even j <;> simp [hj, preS]

end DualSetup

section WardS

variable {K : Type*} [Field K] {a b x0 y0 : K}

lemma two_fst_dn : (2 : K[ε]).fst = 2 := by
  have h : ((2 : ℕ) : K[ε]) = 2 := by rw [Nat.cast_ofNat]
  rw [← h, TrivSqZeroExt.fst_natCast]
  norm_num

lemma two_snd_dn : (2 : K[ε]).snd = 0 := by
  have h : ((2 : ℕ) : K[ε]) = 2 := by rw [Nat.cast_ofNat]
  rw [← h, TrivSqZeroExt.snd_natCast]

lemma WS_fst (j : ℤ) :
    (WS a b x0 y0 j).fst = ((shortCurve a b).ψ j).evalEval x0 y0 := by
  have h2 : ((TrivSqZeroExt.fstHom K K K).toRingHom) (2 * yS a x0 y0) = 2 * y0 := by
    show (2 * yS a x0 y0).fst = 2 * y0
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, yS_fst]
  have hc : ((TrivSqZeroExt.fstHom K K K).toRingHom) (aeval (xS x0) ((shortCurve a b).Ψ₃)) =
      ((shortCurve a b).Ψ₃).eval x0 := aeval_xS_fst _
  have hd : ((TrivSqZeroExt.fstHom K K K).toRingHom) (aeval (xS x0) ((shortCurve a b).preΨ₄)) =
      ((shortCurve a b).preΨ₄).eval x0 := aeval_xS_fst _
  calc (WS a b x0 y0 j).fst
      = (TrivSqZeroExt.fstHom K K K)
          (normEDS (2 * yS a x0 y0) (aeval (xS x0) ((shortCurve a b).Ψ₃))
            (aeval (xS x0) ((shortCurve a b).preΨ₄)) j) := rfl
    _ = normEDS (2 * y0) (((shortCurve a b).Ψ₃).eval x0)
          (((shortCurve a b).preΨ₄).eval x0) j := by
        have h := map_normEDS (f := (TrivSqZeroExt.fstHom K K K).toRingHom)
          (b := 2 * yS a x0 y0) (c := aeval (xS x0) ((shortCurve a b).Ψ₃))
          (d := aeval (xS x0) ((shortCurve a b).preΨ₄)) j
        rw [h2, hc, hd] at h
        exact h
    _ = ((shortCurve a b).ψ j).evalEval x0 y0 := by
        rw [show (2 * y0) = ((shortCurve a b).ψ₂).evalEval x0 y0 from by
          rw [← WeierstrassCurve.ψ_two, shortCurve_ψ₂_evalEval],
          ← Imscribing.Millennium.BSDYWStep.shortψ_eval_normEDS a b j]

lemma WS_ward (m n : ℤ) :
    WS a b x0 y0 (m + n) * WS a b x0 y0 (m - n) =
      WS a b x0 y0 (m + 1) * WS a b x0 y0 (m - 1) * (WS a b x0 y0 n) ^ 2 -
        WS a b x0 y0 (n + 1) * WS a b x0 y0 (n - 1) * (WS a b x0 y0 m) ^ 2 := by
  have h := Imscribing.Millennium.BSDEDS.Ward.edsIdentity_normEDS (R := K[ε])
    (b := 2 * yS a x0 y0) (c := aeval (xS x0) ((shortCurve a b).Ψ₃))
    (d := aeval (xS x0) ((shortCurve a b).preΨ₄)) m n
  simpa [WS, Imscribing.Millennium.BSDEDS.EDSIdentity] using h

/-- The `x`-coordinate candidate over `K[ε]`: `Φ_k(xS)/ΨSq_k(xS)`. -/
noncomputable def Bk (a b x0 y0 : K) (k : ℕ) : K[ε] :=
  aeval (xS x0) ((shortCurve a b).Φ (k : ℤ)) *
    (aeval (xS x0) ((shortCurve a b).ΨSq (k : ℤ)))⁻¹

/-- The `y`-coordinate candidate over `K[ε]`: `ψ_{2k}/(2ψ_k⁴)` at `(xS,yS)`. -/
noncomputable def Zk (a b x0 y0 : K) (k : ℕ) : K[ε] :=
  WS a b x0 y0 (2 * (k : ℤ)) * (2 * (WS a b x0 y0 (k : ℤ)) ^ 4)⁻¹

lemma Bk_eq (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) {k : ℕ}
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0) :
    Bk a b x0 y0 k = xS x0 - WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
      ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹ := by
  have heq' : (shortCurve a b).toAffine.Equation x0 y0 := by
    rw [Affine.equation_iff]
    simp [shortCurve, heq]
  have hΨne : (aeval (xS x0) ((shortCurve a b).ΨSq (k : ℤ))).fst ≠ 0 := by
    rw [aeval_xS_fst, ← ψ_sq_evalEval_eq_ΨSq_eval heq']
    exact pow_ne_zero 2 hψk
  have hcanc := TrivSqZeroExt.mul_inv_cancel (x := aeval (xS x0) ((shortCurve a b).ΨSq (k : ℤ)))
    hΨne
  rw [preS_sq_ΨSqS heq h2y] at hcanc
  have hT : preS a b x0 ((k : ℤ) + 1) * preS a b x0 ((k : ℤ) - 1) *
        (if Even (k : ℤ) then 1 else aeval (xS x0) ((shortCurve a b).Ψ₂Sq)) =
      WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) := by
    rw [WS_eq_preS heq h2y, WS_eq_preS heq h2y, aeval_Ψ₂Sq heq h2y]
    by_cases hk : Even (k : ℤ)
    · have h1 : ¬Even ((k : ℤ) + 1) := by
        rw [Int.even_add_one]; exact not_not_intro hk
      have h2 : ¬Even ((k : ℤ) - 1) := by
        rw [Int.even_sub_one]; exact not_not_intro hk
      simp [hk, h1, h2]
    · have h1 : Even ((k : ℤ) + 1) := by
        rw [Int.even_add_one]; exact hk
      have h2 : Even ((k : ℤ) - 1) := by
        rw [Int.even_sub_one]; exact hk
      simp [hk, h1, h2]
      ring
  unfold Bk
  rw [ΦS_eq, preS_sq_ΨSqS heq h2y, hT]
  linear_combination (xS x0) * hcanc

lemma Zk_fst (k : ℕ) :
    (Zk a b x0 y0 k).fst =
      ((shortCurve a b).ψ (2 * (k : ℤ))).evalEval x0 y0 *
        (2 * (((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0) ^ 4)⁻¹ := by
  simp [Zk, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, TrivSqZeroExt.fst_pow, two_fst_dn,
    WS_fst]

lemma Bk_fst (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) {k : ℕ}
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0) :
    (Bk a b x0 y0 k).fst =
      x0 - ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 *
        ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 *
        ((((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0) ^ 2)⁻¹ := by
  rw [Bk_eq heq h2y hψk]
  simp [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
    TrivSqZeroExt.fst_pow, xS_fst, WS_fst]

end WardS

section TangentStep

variable {K : Type*} [Field K] {a b x0 y0 : K}

/-- The tangent slope at `(xS, yS)` over `K[ε]`. -/
noncomputable def lamT_dn (a x0 y0 : K) : K[ε] :=
  (3 * (xS x0) ^ 2 + inl a) * (2 * yS a x0 y0)⁻¹

/-- The recursively defined dual-number points: `Qseq 1 = (xS,yS)`, `Qseq 2` by
    the tangent formula, `Qseq (n+3)` by the chord formula from `Qseq (n+2)` and `Qseq 1`. -/
noncomputable def Qseq (a b x0 y0 : K) : ℕ → K[ε] × K[ε]
  | 0 => (xS x0, yS a x0 y0)
  | 1 => (xS x0, yS a x0 y0)
  | 2 => (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0,
      lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0)
  | (n + 3) => let Q := Qseq a b x0 y0 (n + 2)
      let lam := (yS a x0 y0 - Q.2) * (xS x0 - Q.1)⁻¹
      (lam ^ 2 - Q.1 - xS x0, lam * (Q.1 - (lam ^ 2 - Q.1 - xS x0)) - Q.2)

/-- The three properties of the `k`-th dual-number point: it equals `(Bk, Zk)`,
    lies on the curve over `K[ε]`, and satisfies the tangent-scaling invariant. -/
def Triple (a b x0 y0 : K) (k : ℕ) (xk yk : K[ε]) : Prop :=
  xk = Bk a b x0 y0 k ∧ yk = Zk a b x0 y0 k ∧
    yk ^ 2 = xk ^ 3 + inl a * xk + inl b ∧ xk.snd * y0 = (k : K) * yk.fst

lemma triple_one (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    Triple a b x0 y0 1 (xS x0) (yS a x0 y0) := by
  have h2ne : (2 : K) ≠ 0 := (mul_ne_zero_iff.mp h2y).1
  have hinv2S : (2 : K[ε]) * (2 : K[ε])⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by rw [two_fst_dn]; exact h2ne)
  have hWS1 : WS a b x0 y0 1 = 1 := by simp [WS]
  have hWS2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
  refine ⟨?_, ?_, yS_sq heq h2y, by simp [xS_snd, yS_fst]⟩
  · simp [Bk]
  · have hZ1 : Zk a b x0 y0 1 = (2 * yS a x0 y0) * (2 : K[ε])⁻¹ := by
      simp [Zk, hWS1, hWS2]
    rw [hZ1]
    linear_combination -(yS a x0 y0) * hinv2S

lemma psi3S_form :
    aeval (xS x0) ((shortCurve a b).Ψ₃) =
      3 * (xS x0) ^ 4 + 6 * inl a * (xS x0) ^ 2 + 12 * inl b * (xS x0) - (inl a) ^ 2 := by
  have hderiv3 : ((shortCurve a b).Ψ₃).derivative.eval x0 =
      12 * x0 ^ 3 + 12 * a * x0 + 12 * b := by
    simp [WeierstrassCurve.Ψ₃, shortCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, derivative_pow, derivative_C, derivative_X,
      eval_pow, eval_C, eval_X]
    ring
  apply TrivSqZeroExt.ext
  · rw [aeval_xS_fst, short_Ψ₃_eval]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_pow, xS_fst, TrivSqZeroExt.fst_inl,
      show (3 : K[ε]).fst = 3 from TrivSqZeroExt.fst_natCast 3,
      show (6 : K[ε]).fst = 6 from TrivSqZeroExt.fst_natCast 6,
      show (12 : K[ε]).fst = 12 from TrivSqZeroExt.fst_natCast 12]
  · rw [aeval_xS_snd, hderiv3]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, xS_fst, xS_snd,
      show (3 : K[ε]).fst = 3 from TrivSqZeroExt.fst_natCast 3,
      show (3 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 3,
      show (6 : K[ε]).fst = 6 from TrivSqZeroExt.fst_natCast 6,
      show (6 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 6,
      show (12 : K[ε]).fst = 12 from TrivSqZeroExt.fst_natCast 12,
      show (12 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 12,
      smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, Nat.pred_eq_sub_one,
      show (4 : ℕ) - 1 = 3 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    ring

lemma pre4S_form :
    aeval (xS x0) ((shortCurve a b).preΨ₄) =
      2 * (xS x0) ^ 6 + 10 * inl a * (xS x0) ^ 4 + 40 * inl b * (xS x0) ^ 3 -
        10 * (inl a) ^ 2 * (xS x0) ^ 2 - 8 * inl a * inl b * (xS x0) -
        2 * (inl a) ^ 3 - 16 * (inl b) ^ 2 := by
  have hform4 : (shortCurve a b).preΨ₄ =
      2 * X ^ 6 + C (10 * a) * X ^ 4 + C (40 * b) * X ^ 3 - C (10 * a ^ 2) * X ^ 2 -
        C (8 * a * b) * X - C (2 * a ^ 3) - C (16 * b ^ 2) := by
    simp [WeierstrassCurve.preΨ₄, shortCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    simp only [C_ofNat]
    ring
  have heval4 : ((shortCurve a b).preΨ₄).eval x0 =
      2 * x0 ^ 6 + 10 * a * x0 ^ 4 + 40 * b * x0 ^ 3 - 10 * a ^ 2 * x0 ^ 2 -
        8 * a * b * x0 - 2 * a ^ 3 - 16 * b ^ 2 := by
    rw [hform4]
    simp
  have hderiv4 : ((shortCurve a b).preΨ₄).derivative.eval x0 =
      12 * x0 ^ 5 + 40 * a * x0 ^ 3 + 120 * b * x0 ^ 2 - 20 * a ^ 2 * x0 - 8 * a * b := by
    rw [hform4]
    simp [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C,
      derivative_X]
    ring
  apply TrivSqZeroExt.ext
  · rw [aeval_xS_fst, heval4]
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_pow, xS_fst, TrivSqZeroExt.fst_inl,
      show (2 : K[ε]).fst = 2 from TrivSqZeroExt.fst_natCast 2,
      show (8 : K[ε]).fst = 8 from TrivSqZeroExt.fst_natCast 8,
      show (10 : K[ε]).fst = 10 from TrivSqZeroExt.fst_natCast 10,
      show (16 : K[ε]).fst = 16 from TrivSqZeroExt.fst_natCast 16,
      show (40 : K[ε]).fst = 40 from TrivSqZeroExt.fst_natCast 40]
  · rw [aeval_xS_snd, hderiv4]
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, xS_fst, xS_snd,
      show (2 : K[ε]).fst = 2 from TrivSqZeroExt.fst_natCast 2,
      show (2 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 2,
      show (8 : K[ε]).fst = 8 from TrivSqZeroExt.fst_natCast 8,
      show (8 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 8,
      show (10 : K[ε]).fst = 10 from TrivSqZeroExt.fst_natCast 10,
      show (10 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 10,
      show (16 : K[ε]).fst = 16 from TrivSqZeroExt.fst_natCast 16,
      show (16 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 16,
      show (40 : K[ε]).fst = 40 from TrivSqZeroExt.fst_natCast 40,
      show (40 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 40,
      smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, Nat.pred_eq_sub_one,
      show (6 : ℕ) - 1 = 5 from rfl, show (4 : ℕ) - 1 = 3 from rfl,
      show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    ring

lemma tangent_x2 (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0 = Bk a b x0 y0 2 := by
  have hcurveS : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
  have h2ySfst : (2 * yS a x0 y0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, yS_fst]; exact h2y
  have hinv2yS : (2 * yS a x0 y0) * (2 * yS a x0 y0)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel h2ySfst
  have hinv2pow : ((2 * yS a x0 y0) ^ 2) * ((2 * yS a x0 y0) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow]; exact pow_ne_zero 2 h2ySfst)
  have hψ2 : ((shortCurve a b).ψ ((2 : ℕ) : ℤ)).evalEval x0 y0 ≠ 0 := by
    push_cast
    rw [shortCurve_ψ₂_evalEval]
    exact h2y
  have hWS1 : WS a b x0 y0 1 = 1 := by simp [WS]
  have hWS2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
  have hWS3 : WS a b x0 y0 3 = aeval (xS x0) ((shortCurve a b).Ψ₃) := by simp [WS]
  have hBk2' : Bk a b x0 y0 2 =
      xS x0 - aeval (xS x0) ((shortCurve a b).Ψ₃) * ((2 * yS a x0 y0) ^ 2)⁻¹ := by
    have h := Bk_eq heq h2y (k := 2) hψ2
    simp only [show ((2 : ℕ) : ℤ) = 2 from rfl, show ((2 : ℤ) + 1) = 3 from rfl,
      show ((2 : ℤ) - 1) = 1 from rfl] at h
    rw [hWS1, hWS2, hWS3] at h
    simpa using h
  have hmul : (2 * yS a x0 y0) ^ 2 * (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0) =
      (2 * yS a x0 y0) ^ 2 * Bk a b x0 y0 2 := by
    rw [hBk2', psi3S_form]
    unfold lamT_dn
    linear_combination
      ((3 * (xS x0) ^ 2 + inl a) ^ 2 * ((2 * yS a x0 y0) * (2 * yS a x0 y0)⁻¹ + 1)) * hinv2yS +
        (3 * (xS x0) ^ 4 + 6 * inl a * (xS x0) ^ 2 + 12 * inl b * (xS x0) - (inl a) ^ 2) *
          hinv2pow +
        (-12 * (xS x0)) * hcurveS
  calc lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0
      = ((2 * yS a x0 y0) ^ 2 * (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) *
          ((2 * yS a x0 y0) ^ 2)⁻¹ := by
        linear_combination -(lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0) * hinv2pow
    _ = ((2 * yS a x0 y0) ^ 2 * Bk a b x0 y0 2) * ((2 * yS a x0 y0) ^ 2)⁻¹ := by
        rw [hmul]
    _ = Bk a b x0 y0 2 := by
        linear_combination (Bk a b x0 y0 2) * hinv2pow

set_option maxHeartbeats 1600000 in
lemma tangent_y2 (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0 =
      Zk a b x0 y0 2 := by
  have h2ne : (2 : K) ≠ 0 := (mul_ne_zero_iff.mp h2y).1
  have hcurveS : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
  have h2ySfst : (2 * yS a x0 y0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, yS_fst]; exact h2y
  have hinv2yS : (2 * yS a x0 y0) * (2 * yS a x0 y0)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel h2ySfst
  have hinv2pow : ((2 * yS a x0 y0) ^ 2) * ((2 * yS a x0 y0) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow]; exact pow_ne_zero 2 h2ySfst)
  have htan : lamT_dn a x0 y0 * (2 * yS a x0 y0) = 3 * (xS x0) ^ 2 + inl a := by
    unfold lamT_dn
    linear_combination (3 * (xS x0) ^ 2 + inl a) * hinv2yS
  have hψ2 : ((shortCurve a b).ψ ((2 : ℕ) : ℤ)).evalEval x0 y0 ≠ 0 := by
    push_cast
    rw [shortCurve_ψ₂_evalEval]
    exact h2y
  have hWS1 : WS a b x0 y0 1 = 1 := by simp [WS]
  have hWS2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
  have hWS3 : WS a b x0 y0 3 = aeval (xS x0) ((shortCurve a b).Ψ₃) := by simp [WS]
  have hBk2' : Bk a b x0 y0 2 =
      xS x0 - aeval (xS x0) ((shortCurve a b).Ψ₃) * ((2 * yS a x0 y0) ^ 2)⁻¹ := by
    have h := Bk_eq heq h2y (k := 2) hψ2
    simp only [show ((2 : ℕ) : ℤ) = 2 from rfl, show ((2 : ℤ) + 1) = 3 from rfl,
      show ((2 : ℤ) - 1) = 1 from rfl] at h
    rw [hWS1, hWS2, hWS3] at h
    simpa using h
  have hx2sub : xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0) =
      aeval (xS x0) ((shortCurve a b).Ψ₃) * ((2 * yS a x0 y0) ^ 2)⁻¹ := by
    rw [tangent_x2 heq h2y, hBk2']
    ring
  have hkey : 2 * (3 * (xS x0) ^ 2 + inl a) * aeval (xS x0) ((shortCurve a b).Ψ₃) -
        16 * (yS a x0 y0) ^ 4 = aeval (xS x0) ((shortCurve a b).preΨ₄) := by
    rw [psi3S_form, pre4S_form]
    linear_combination
      (-16 * ((yS a x0 y0) ^ 2 + ((xS x0) ^ 3 + inl a * (xS x0) + inl b))) * hcurveS
  have hWS4 : WS a b x0 y0 4 =
      aeval (xS x0) ((shortCurve a b).preΨ₄) * (2 * yS a x0 y0) := by
    show normEDS (2 * yS a x0 y0) _ _ 4 = _
    rw [normEDS_four]
  have hZk2' : Zk a b x0 y0 2 =
      aeval (xS x0) ((shortCurve a b).preΨ₄) * (2 * yS a x0 y0) *
        (2 * (2 * yS a x0 y0) ^ 4)⁻¹ := by
    unfold Zk
    simp only [show ((2 : ℕ) : ℤ) = 2 from rfl, show (2 * (2 : ℤ)) = 4 from rfl]
    rw [hWS2, hWS4]
  have hUfst : (2 * (2 * yS a x0 y0) ^ 4).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, TrivSqZeroExt.fst_pow]
    exact mul_ne_zero h2ne (pow_ne_zero 4 h2ySfst)
  have hinvU : (2 * (2 * yS a x0 y0) ^ 4) * (2 * (2 * yS a x0 y0) ^ 4)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel hUfst
  have hU : (2 * (2 * yS a x0 y0) ^ 4) *
        (lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0) =
      (2 * (2 * yS a x0 y0) ^ 4) * Zk a b x0 y0 2 := by
    rw [hx2sub, hZk2']
    linear_combination
      (2 * aeval (xS x0) ((shortCurve a b).Ψ₃) * (2 * yS a x0 y0)) * htan +
        (2 * aeval (xS x0) ((shortCurve a b).Ψ₃) * lamT_dn a x0 y0 * (2 * yS a x0 y0) ^ 2) *
          hinv2pow +
        (-(aeval (xS x0) ((shortCurve a b).preΨ₄) * (2 * yS a x0 y0))) * hinvU +
        (2 * yS a x0 y0) * hkey
  calc lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0
      = ((2 * (2 * yS a x0 y0) ^ 4) *
          (lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) -
            yS a x0 y0)) * (2 * (2 * yS a x0 y0) ^ 4)⁻¹ := by
        linear_combination
          -(lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) -
            yS a x0 y0) * hinvU
    _ = ((2 * (2 * yS a x0 y0) ^ 4) * Zk a b x0 y0 2) *
          (2 * (2 * yS a x0 y0) ^ 4)⁻¹ := by rw [hU]
    _ = Zk a b x0 y0 2 := by
        linear_combination (Zk a b x0 y0 2) * hinvU

lemma tangent_inv (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0).snd * y0 =
      ((2 : ℕ) : K) * (lamT_dn a x0 y0 *
        (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0).fst := by
  have hcurveS : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
  have h2ySfst : (2 * yS a x0 y0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, yS_fst]; exact h2y
  have hinv2yS : (2 * yS a x0 y0) * (2 * yS a x0 y0)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel h2ySfst
  have htan : lamT_dn a x0 y0 * (2 * yS a x0 y0) = 3 * (xS x0) ^ 2 + inl a := by
    unfold lamT_dn
    linear_combination (3 * (xS x0) ^ 2 + inl a) * hinv2yS
  have hfsttan : (lamT_dn a x0 y0).fst * (2 * y0) = 3 * x0 ^ 2 + a := by
    have h := congrArg TrivSqZeroExt.fst htan
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_pow, xS_fst,
      TrivSqZeroExt.fst_inl, two_fst_dn, yS_fst,
      show (3 : K[ε]).fst = 3 from TrivSqZeroExt.fst_natCast 3] at h
    exact h
  have hsndtan : (lamT_dn a x0 y0).fst * (2 * (yS a x0 y0).snd) +
        (lamT_dn a x0 y0).snd * (2 * y0) = 6 * x0 := by
    have h := congrArg TrivSqZeroExt.snd htan
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_pow,
      TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_mul, xS_fst, xS_snd, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inl, two_fst_dn, two_snd_dn, yS_fst, smul_eq_mul, nsmul_eq_mul,
      op_smul_eq_smul,
      show (3 : K[ε]).fst = 3 from TrivSqZeroExt.fst_natCast 3,
      show (3 : K[ε]).snd = 0 from TrivSqZeroExt.snd_natCast 3, Nat.pred_eq_sub_one,
      show (2 : ℕ) - 1 = 1 from rfl, mul_zero, add_zero, zero_mul] at h
    have ht : (2 : K) * y0 * (yS a x0 y0).snd = 3 * x0 ^ 2 + a := by
      rw [yS_snd, ← mul_div_assoc]
      exact mul_div_cancel_left₀ _ h2y
    linear_combination h
  have htdef : (2 : K) * y0 * (yS a x0 y0).snd = 3 * x0 ^ 2 + a := by
    rw [yS_snd, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ h2y
  have htlam : (yS a x0 y0).snd = (lamT_dn a x0 y0).fst := by
    apply mul_left_cancel₀ h2y
    linear_combination htdef - hfsttan
  simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, xS_fst, xS_snd, yS_fst, smul_eq_mul,
    op_smul_eq_smul, Nat.cast_ofNat]
  linear_combination (lamT_dn a x0 y0).fst * hsndtan - 2 * (lamT_dn a x0 y0).fst ^ 2 * htlam

lemma triple_two (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    Triple a b x0 y0 2 (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)
      (lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0) := by
  have hcurveS : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
  have h2ySfst : (2 * yS a x0 y0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, two_fst_dn, yS_fst]; exact h2y
  have hinv2yS : (2 * yS a x0 y0) * (2 * yS a x0 y0)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel h2ySfst
  have htan : lamT_dn a x0 y0 * (2 * yS a x0 y0) = 3 * (xS x0) ^ 2 + inl a := by
    unfold lamT_dn
    linear_combination (3 * (xS x0) ^ 2 + inl a) * hinv2yS
  exact ⟨tangent_x2 heq h2y, tangent_y2 heq h2y,
    curve_add_tangent hcurveS htan, tangent_inv heq h2y⟩

end TangentStep

section ChordStep

variable {K : Type*} [Field K] {a b x0 y0 : K}

lemma Bk_sub_fst_ne (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) {k : ℕ}
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0) :
    (xS x0 - Bk a b x0 y0 k).fst ≠ 0 := by
  rw [TrivSqZeroExt.fst_sub, xS_fst, Bk_fst heq h2y hψk, sub_sub_cancel]
  exact mul_ne_zero (mul_ne_zero hψp1 hψm1) (inv_ne_zero (pow_ne_zero 2 hψk))

lemma Bk_recurrence (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) {k : ℕ}
    (hk : 1 ≤ k)
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0) :
    Bk a b x0 y0 (k + 1) - Bk a b x0 y0 (k - 1) =
      -(WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2) *
        ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ * ((WS a b x0 y0 ((k : ℤ) - 1)) ^ 2)⁻¹ := by
  have hψp1' : ((shortCurve a b).ψ (((k + 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    push_cast
    exact hψp1
  have hψm1' : ((shortCurve a b).ψ (((k - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    have e : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub hk]
      norm_num
    rw [e]
    exact hψm1
  have hBk1 := Bk_eq heq h2y (k := k + 1) hψp1'
  have hBkm1 := Bk_eq heq h2y (k := k - 1) hψm1'
  have e1 : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [e1] at hBkm1
  push_cast at hBk1
  simp only [show ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 by ring,
    show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring,
    show ((k : ℤ) - 1) + 1 = (k : ℤ) by ring,
    show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by ring] at hBk1 hBkm1
  have hWard : WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2 =
      WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 ((k : ℤ) - 1)) ^ 2 -
        WS a b x0 y0 (k : ℤ) * WS a b x0 y0 ((k : ℤ) - 2) * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2 := by
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) ((k : ℤ) + 1) ((k : ℤ) - 1)
    simp only [show ((k : ℤ) + 1) + ((k : ℤ) - 1) = 2 * (k : ℤ) by ring,
      show ((k : ℤ) + 1) - ((k : ℤ) - 1) = 2 by ring,
      show ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 by ring,
      show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring,
      show ((k : ℤ) - 1) + 1 = (k : ℤ) by ring,
      show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by ring] at h
    exact h
  have hinvA2 : (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2 * ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψp1)
  have hinvB2 : (WS a b x0 y0 ((k : ℤ) - 1)) ^ 2 * ((WS a b x0 y0 ((k : ℤ) - 1)) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψm1)
  rw [hBk1, hBkm1]
  linear_combination
    (((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ * ((WS a b x0 y0 ((k : ℤ) - 1)) ^ 2)⁻¹) * hWard +
      (WS a b x0 y0 (k : ℤ) * WS a b x0 y0 ((k : ℤ) + 2) *
        ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹) * hinvB2 +
      (-(WS a b x0 y0 (k : ℤ) * WS a b x0 y0 ((k : ℤ) - 2) *
        ((WS a b x0 y0 ((k : ℤ) - 1)) ^ 2)⁻¹)) * hinvA2

set_option maxHeartbeats 1600000 in
lemma y_step (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) {k : ℕ}
    (hk : 2 ≤ k)
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0) :
    (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
        (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k =
      Zk a b x0 y0 (k + 1) := by
  have h2ne : (2 : K) ≠ 0 := (mul_ne_zero_iff.mp h2y).1
  have hWS1 : WS a b x0 y0 1 = 1 := by simp [WS]
  have ht2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
  have hψp1' : ((shortCurve a b).ψ (((k + 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    push_cast
    exact hψp1
  have hBk := Bk_eq heq h2y hψk
  have hBk1 := Bk_eq heq h2y (k := k + 1) hψp1'
  push_cast at hBk1
  simp only [show ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 by ring,
    show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring] at hBk1
  have hdiff1 : Bk a b x0 y0 k - Bk a b x0 y0 (k + 1) =
      WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 (k : ℤ) *
        ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ -
        WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
          ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹ := by
    rw [hBk, hBk1]
    ring
  have hZk : Zk a b x0 y0 k =
      WS a b x0 y0 (2 * (k : ℤ)) * (2 * (WS a b x0 y0 (k : ℤ)) ^ 4)⁻¹ := rfl
  have hZk1 : Zk a b x0 y0 (k + 1) =
      WS a b x0 y0 (2 * ((k : ℤ) + 1)) * (2 * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4)⁻¹ := by
    unfold Zk
    push_cast
    ring_nf
  have hinv_a : WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 ((k : ℤ) - 1))⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by rw [WS_fst]; exact hψm1)
  have hinv_b2 : (WS a b x0 y0 (k : ℤ)) ^ 2 * ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψk)
  have hinv_c2 : (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2 * ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψp1)
  have hinv_b4 : (WS a b x0 y0 (k : ℤ)) ^ 4 * ((WS a b x0 y0 (k : ℤ)) ^ 4)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 4 hψk)
  have hinv_2S : (2 : K[ε]) * (2 : K[ε])⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by rw [two_fst_dn]; exact h2ne)
  have hinv_2b4 : (2 * (WS a b x0 y0 (k : ℤ)) ^ 4) * (2 * (WS a b x0 y0 (k : ℤ)) ^ 4)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_mul, two_fst_dn, TrivSqZeroExt.fst_pow, WS_fst]
      exact mul_ne_zero h2ne (pow_ne_zero 4 hψk))
  have hinv_2c4 : (2 * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4) *
        (2 * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by
      rw [TrivSqZeroExt.fst_mul, two_fst_dn, TrivSqZeroExt.fst_pow, WS_fst]
      exact mul_ne_zero h2ne (pow_ne_zero 4 hψp1))
  have hdiff_ne : (xS x0 - Bk a b x0 y0 k).fst ≠ 0 :=
    Bk_sub_fst_ne heq h2y hψm1 hψk hψp1
  have hlamrel : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (xS x0 - Bk a b x0 y0 k) = yS a x0 y0 - Zk a b x0 y0 k := by
    calc ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 k)
        = (yS a x0 y0 - Zk a b x0 y0 k) *
            ((xS x0 - Bk a b x0 y0 k)⁻¹ * (xS x0 - Bk a b x0 y0 k)) := by ring
      _ = yS a x0 y0 - Zk a b x0 y0 k := by
          rw [TrivSqZeroExt.inv_mul_cancel hdiff_ne]; ring
  have hlamrel2 : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
          ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹) = yS a x0 y0 - Zk a b x0 y0 k := by
    have hsub : xS x0 - Bk a b x0 y0 k =
        WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
          ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹ := by
      rw [hBk]; ring
    calc ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
            ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹)
        = ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
            (xS x0 - Bk a b x0 y0 k) := by rw [hsub]
      _ = yS a x0 y0 - Zk a b x0 y0 k := hlamrel
  have hlamca : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1)) =
      (yS a x0 y0 - Zk a b x0 y0 k) * (WS a b x0 y0 (k : ℤ)) ^ 2 := by
    linear_combination (WS a b x0 y0 (k : ℤ)) ^ 2 * hlamrel2 +
      (-(((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1)))) * hinv_b2
  have hHpt : WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2 =
      WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 ((k : ℤ) - 1)) ^ 2 -
        WS a b x0 y0 (k : ℤ) * WS a b x0 y0 ((k : ℤ) - 2) *
          (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2 := by
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) ((k : ℤ) + 1) ((k : ℤ) - 1)
    simp only [show ((k : ℤ) + 1) + ((k : ℤ) - 1) = 2 * (k : ℤ) by ring,
      show ((k : ℤ) + 1) - ((k : ℤ) - 1) = 2 by ring,
      show ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 by ring,
      show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring,
      show ((k : ℤ) - 1) + 1 = (k : ℤ) by ring,
      show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by ring] at h
    exact h
  have hHqt : WS a b x0 y0 (2 * ((k : ℤ) + 1)) * WS a b x0 y0 2 =
      WS a b x0 y0 ((k : ℤ) + 3) * WS a b x0 y0 ((k : ℤ) + 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 -
        WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
          (WS a b x0 y0 ((k : ℤ) + 2)) ^ 2 := by
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) ((k : ℤ) + 2) (k : ℤ)
    simp only [show ((k : ℤ) + 2) + (k : ℤ) = 2 * ((k : ℤ) + 1) by ring,
      show ((k : ℤ) + 2) - (k : ℤ) = 2 by ring,
      show ((k : ℤ) + 2) + 1 = (k : ℤ) + 3 by ring,
      show ((k : ℤ) + 2) - 1 = (k : ℤ) + 1 by ring] at h
    exact h
  have hD1 : WS a b x0 y0 ((k : ℤ) + 3) * WS a b x0 y0 ((k : ℤ) - 1) =
      WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 2) ^ 2 -
        WS a b x0 y0 3 * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2 := by
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) ((k : ℤ) + 1) 2
    simp only [show ((k : ℤ) + 1) + 2 = (k : ℤ) + 3 by ring,
      show ((k : ℤ) + 1) - 2 = (k : ℤ) - 1 by ring,
      show ((k : ℤ) + 1) + 1 = (k : ℤ) + 2 by ring,
      show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring,
      show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring] at h
    rw [hWS1] at h
    simpa using h
  have hD2 : WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 ((k : ℤ) - 2) =
      WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 2) ^ 2 -
        WS a b x0 y0 3 * (WS a b x0 y0 (k : ℤ)) ^ 2 := by
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) (k : ℤ) 2
    simp only [show (2 : ℤ) + 1 = 3 by ring, show (2 : ℤ) - 1 = 1 by ring] at h
    rw [hWS1] at h
    simpa using h
  have hPmul : WS a b x0 y0 2 *
        (WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) * WS a b x0 y0 (2 * ((k : ℤ) + 1)) +
          WS a b x0 y0 2 * WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
            (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 -
          WS a b x0 y0 2 * (WS a b x0 y0 (k : ℤ)) ^ 4 * WS a b x0 y0 ((k : ℤ) + 2) *
            WS a b x0 y0 ((k : ℤ) + 1) +
          WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 ((k : ℤ) + 2) *
            WS a b x0 y0 ((k : ℤ) + 1)) = 0 := by
    linear_combination
      (WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ)) * hHqt +
        (WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 ((k : ℤ) + 1)) * hHpt +
        (WS a b x0 y0 (k : ℤ) * WS a b x0 y0 ((k : ℤ) + 1) * (WS a b x0 y0 (k : ℤ)) ^ 2) * hD1 +
        (-(WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 3)) * hD2
  have hP0 : WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
        WS a b x0 y0 (2 * ((k : ℤ) + 1)) +
      WS a b x0 y0 2 * WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
        (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 -
      WS a b x0 y0 2 * (WS a b x0 y0 (k : ℤ)) ^ 4 * WS a b x0 y0 ((k : ℤ) + 2) *
        WS a b x0 y0 ((k : ℤ) + 1) +
      WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 ((k : ℤ) + 2) *
        WS a b x0 y0 ((k : ℤ) + 1) = 0 := by
    have htne : (WS a b x0 y0 2).fst ≠ 0 := by
      rw [WS_fst, shortCurve_ψ₂_evalEval]; exact h2y
    have hinvt : WS a b x0 y0 2 * (WS a b x0 y0 2)⁻¹ = 1 :=
      TrivSqZeroExt.mul_inv_cancel htne
    calc WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
          WS a b x0 y0 (2 * ((k : ℤ) + 1)) +
        WS a b x0 y0 2 * WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
          (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 -
        WS a b x0 y0 2 * (WS a b x0 y0 (k : ℤ)) ^ 4 * WS a b x0 y0 ((k : ℤ) + 2) *
          WS a b x0 y0 ((k : ℤ) + 1) +
        WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 ((k : ℤ) + 2) *
          WS a b x0 y0 ((k : ℤ) + 1)
        = (WS a b x0 y0 2)⁻¹ * (WS a b x0 y0 2 *
            (WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
              WS a b x0 y0 (2 * ((k : ℤ) + 1)) +
            WS a b x0 y0 2 * WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
              (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 -
            WS a b x0 y0 2 * (WS a b x0 y0 (k : ℤ)) ^ 4 * WS a b x0 y0 ((k : ℤ) + 2) *
              WS a b x0 y0 ((k : ℤ) + 1) +
            WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 ((k : ℤ) + 2) *
              WS a b x0 y0 ((k : ℤ) + 1))) := by
          linear_combination
            -(WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
              WS a b x0 y0 (2 * ((k : ℤ) + 1)) +
            WS a b x0 y0 2 * WS a b x0 y0 ((k : ℤ) - 1) * WS a b x0 y0 (k : ℤ) *
              (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 -
            WS a b x0 y0 2 * (WS a b x0 y0 (k : ℤ)) ^ 4 * WS a b x0 y0 ((k : ℤ) + 2) *
              WS a b x0 y0 ((k : ℤ) + 1) +
            WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 ((k : ℤ) + 2) *
              WS a b x0 y0 ((k : ℤ) + 1)) * hinvt
      _ = 0 := by rw [hPmul]; simp
  have hUfst : (WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
        (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow, two_fst_dn, WS_fst, WS_fst, WS_fst]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hψm1 (pow_ne_zero 2 hψk)) h2ne)
      (pow_ne_zero 4 hψp1)
  have hinvU : (WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
        (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4) *
      (WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
        (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4)⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel hUfst
  have hU : (WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
        (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4) *
      ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
          (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k -
        Zk a b x0 y0 (k + 1)) = 0 := by
    rw [hdiff1]
    linear_combination
      (-(2 * (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4 * WS a b x0 y0 ((k : ℤ) - 1) *
        (WS a b x0 y0 (k : ℤ)) ^ 2)) * hlamrel2 +
        (2 * WS a b x0 y0 ((k : ℤ) + 2) * (WS a b x0 y0 (k : ℤ)) ^ 3 *
          WS a b x0 y0 ((k : ℤ) + 1)) * hlamca +
        (2 * WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 3 *
          WS a b x0 y0 ((k : ℤ) + 2) *
          ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (WS a b x0 y0 ((k : ℤ) + 1)) ^ 2) * hinv_c2 +
        (-(2 * WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 ((k : ℤ) + 1) *
          (WS a b x0 y0 (k : ℤ)) ^ 5)) * hZk +
        (-(WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 (k : ℤ) *
          WS a b x0 y0 (2 * (k : ℤ)))) * hinv_2b4 +
        (-(WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
          (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4)) * hZk1 +
        (-(WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 *
          WS a b x0 y0 (2 * ((k : ℤ) + 1)))) * hinv_2c4 +
        (-(WS a b x0 y0 ((k : ℤ) + 2) * WS a b x0 y0 ((k : ℤ) + 1) *
            (WS a b x0 y0 (k : ℤ)) ^ 5) +
          WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 *
            (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4) * ht2 +
        (-WS a b x0 y0 (k : ℤ)) * hP0
  have hdiff0 : (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
        (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k -
      Zk a b x0 y0 (k + 1) = 0 := by
    calc (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
          (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k -
        Zk a b x0 y0 (k + 1)
        = (WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
            (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4)⁻¹ *
          ((WS a b x0 y0 ((k : ℤ) - 1) * (WS a b x0 y0 (k : ℤ)) ^ 2 * 2 *
            (WS a b x0 y0 ((k : ℤ) + 1)) ^ 4) *
          ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
            (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k -
            Zk a b x0 y0 (k + 1))) := by
          linear_combination
            -((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
              (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k -
              Zk a b x0 y0 (k + 1)) * hinvU
      _ = 0 := by rw [hU]; simp
  exact sub_eq_zero.mp hdiff0

lemma invariant_step (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {k : ℕ} {lam : K[ε]}
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0)
    (hψ2k : ((shortCurve a b).ψ (2 * (k : ℤ))).evalEval x0 y0 ≠ 0)
    (hDk : (Bk a b x0 y0 k).snd * y0 = (k : K) * (Zk a b x0 y0 k).fst)
    (hcurveS : (Zk a b x0 y0 k) ^ 2 =
      (Bk a b x0 y0 k) ^ 3 + inl a * (Bk a b x0 y0 k) + inl b)
    (hslopeS : lam * (xS x0 - Bk a b x0 y0 k) = yS a x0 y0 - Zk a b x0 y0 k) :
    (lam ^ 2 - Bk a b x0 y0 k - xS x0).snd * y0 =
      ((k + 1 : ℕ) : K) * (lam * (Bk a b x0 y0 k -
        (lam ^ 2 - Bk a b x0 y0 k - xS x0)) - Zk a b x0 y0 k).fst := by
  have hηne : (Zk a b x0 y0 k).fst ≠ 0 := by
    rw [Zk_fst]
    exact mul_ne_zero hψ2k (inv_ne_zero (mul_ne_zero h2ne (pow_ne_zero 4 hψk)))
  have huξ : x0 - (Bk a b x0 y0 k).fst ≠ 0 := by
    rw [Bk_fst heq h2y hψk, sub_sub_cancel]
    exact mul_ne_zero (mul_ne_zero hψp1 hψm1) (inv_ne_zero (pow_ne_zero 2 hψk))
  have hcurveK : (Zk a b x0 y0 k).fst ^ 2 =
      (Bk a b x0 y0 k).fst ^ 3 + a * (Bk a b x0 y0 k).fst + b := by
    have h := congrArg TrivSqZeroExt.fst hcurveS
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl] at h
    exact h
  have hcurveS_snd : 2 * (Zk a b x0 y0 k).fst * (Zk a b x0 y0 k).snd =
      (3 * (Bk a b x0 y0 k).fst ^ 2 + a) * (Bk a b x0 y0 k).snd := by
    have h := congrArg TrivSqZeroExt.snd hcurveS
    simp only [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, mul_zero, add_zero,
      zero_mul, Nat.pred_eq_sub_one, show (3 : ℕ) - 1 = 2 from rfl] at h
    linear_combination h
  have hslope0 : lam.fst * (x0 - (Bk a b x0 y0 k).fst) = y0 - (Zk a b x0 y0 k).fst := by
    have h := congrArg TrivSqZeroExt.fst hslopeS
    simpa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, xS_fst, yS_fst] using h
  have hslopeSnd : lam.fst * (1 - (Bk a b x0 y0 k).snd) +
        lam.snd * (x0 - (Bk a b x0 y0 k).fst) =
      (yS a x0 y0).snd - (Zk a b x0 y0 k).snd := by
    have h := congrArg TrivSqZeroExt.snd hslopeS
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, xS_fst, xS_snd, smul_eq_mul, op_smul_eq_smul] at h
    linear_combination h
  have he1 : 2 * y0 * (yS a x0 y0).snd = 3 * x0 ^ 2 + a := by
    rw [yS_snd, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ h2y
  have hH : lam.fst * (y0 + (Zk a b x0 y0 k).fst) =
      x0 ^ 2 + x0 * (Bk a b x0 y0 k).fst + (Bk a b x0 y0 k).fst ^ 2 + a := by
    have h0 : (x0 - (Bk a b x0 y0 k).fst) *
        (lam.fst * (y0 + (Zk a b x0 y0 k).fst) -
          (x0 ^ 2 + x0 * (Bk a b x0 y0 k).fst + (Bk a b x0 y0 k).fst ^ 2 + a)) = 0 := by
      linear_combination (y0 + (Zk a b x0 y0 k).fst) * hslope0 + heq - hcurveK
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left huξ)
  have hek2p : 2 * y0 * (Zk a b x0 y0 k).snd =
      (k : K) * (3 * (Bk a b x0 y0 k).fst ^ 2 + a) := by
    have h0 : (Zk a b x0 y0 k).fst *
        (2 * y0 * (Zk a b x0 y0 k).snd - (k : K) * (3 * (Bk a b x0 y0 k).fst ^ 2 + a)) = 0 := by
      linear_combination y0 * hcurveS_snd + (3 * (Bk a b x0 y0 k).fst ^ 2 + a) * hDk
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hηne)
  have hgoal : 2 * (x0 - (Bk a b x0 y0 k).fst) *
      ((lam ^ 2 - Bk a b x0 y0 k - xS x0).snd * y0 -
        ((k + 1 : ℕ) : K) * (lam * (Bk a b x0 y0 k -
          (lam ^ 2 - Bk a b x0 y0 k - xS x0)) - Zk a b x0 y0 k).fst) = 0 := by
    simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, xS_fst, xS_snd, smul_eq_mul,
      op_smul_eq_smul, Nat.cast_add, Nat.cast_one]
    linear_combination (4 * y0 * lam.fst) * hslopeSnd + (2 * lam.fst) * he1 +
      (-(2 * lam.fst)) * hek2p +
      (-2 * (x0 - (Bk a b x0 y0 k).fst) + 4 * lam.fst ^ 2) * hDk +
      (2 * ((k : K) + 1) * lam.fst ^ 2 + 2 * (x0 - (Bk a b x0 y0 k).fst)) * hslope0 +
      (2 * ((k : K) - 1) * lam.fst) * hH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left (mul_ne_zero h2ne huξ))


lemma invariant_step_gen (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {m : ℕ} {lam : K[ε]}
    (hDk : (Bk a b x0 y0 m).snd * y0 = (m : K) * (Zk a b x0 y0 m).fst)
    (hD2 : (Bk a b x0 y0 2).snd * y0 = 2 * (Zk a b x0 y0 2).fst)
    (hcurveS : (Zk a b x0 y0 m) ^ 2 =
      (Bk a b x0 y0 m) ^ 3 + inl a * (Bk a b x0 y0 m) + inl b)
    (hcurve2 : (Zk a b x0 y0 2) ^ 2 =
      (Bk a b x0 y0 2) ^ 3 + inl a * (Bk a b x0 y0 2) + inl b)
    (hslopeS : lam * (Bk a b x0 y0 2 - Bk a b x0 y0 m) =
      Zk a b x0 y0 2 - Zk a b x0 y0 m)
    (hηne : (Zk a b x0 y0 m).fst ≠ 0) (hη2ne : (Zk a b x0 y0 2).fst ≠ 0)
    (hξ : (Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst ≠ 0) :
    (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 2).snd * y0 =
      ((m + 2 : ℕ) : K) * (lam * (Bk a b x0 y0 m -
        (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 2)) - Zk a b x0 y0 m).fst := by
  have hcurveK : (Zk a b x0 y0 m).fst ^ 2 =
      (Bk a b x0 y0 m).fst ^ 3 + a * (Bk a b x0 y0 m).fst + b := by
    have h := congrArg TrivSqZeroExt.fst hcurveS
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl] at h
    exact h
  have hcurveK2 : (Zk a b x0 y0 2).fst ^ 2 =
      (Bk a b x0 y0 2).fst ^ 3 + a * (Bk a b x0 y0 2).fst + b := by
    have h := congrArg TrivSqZeroExt.fst hcurve2
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl] at h
    exact h
  have hcurveS_snd : 2 * (Zk a b x0 y0 m).fst * (Zk a b x0 y0 m).snd =
      (3 * (Bk a b x0 y0 m).fst ^ 2 + a) * (Bk a b x0 y0 m).snd := by
    have h := congrArg TrivSqZeroExt.snd hcurveS
    simp only [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, mul_zero, add_zero,
      zero_mul, Nat.pred_eq_sub_one, show (3 : ℕ) - 1 = 2 from rfl] at h
    linear_combination h
  have hcurve2_snd : 2 * (Zk a b x0 y0 2).fst * (Zk a b x0 y0 2).snd =
      (3 * (Bk a b x0 y0 2).fst ^ 2 + a) * (Bk a b x0 y0 2).snd := by
    have h := congrArg TrivSqZeroExt.snd hcurve2
    simp only [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, mul_zero, add_zero,
      zero_mul, Nat.pred_eq_sub_one, show (3 : ℕ) - 1 = 2 from rfl] at h
    linear_combination h
  have hslope0 : lam.fst * ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst) =
      (Zk a b x0 y0 2).fst - (Zk a b x0 y0 m).fst := by
    have h := congrArg TrivSqZeroExt.fst hslopeS
    simpa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub] using h
  have hslopeSnd : lam.fst * ((Bk a b x0 y0 2).snd - (Bk a b x0 y0 m).snd) +
        lam.snd * ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst) =
      (Zk a b x0 y0 2).snd - (Zk a b x0 y0 m).snd := by
    have h := congrArg TrivSqZeroExt.snd hslopeS
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, smul_eq_mul, op_smul_eq_smul] at h
    linear_combination h
  have hek2p : 2 * y0 * (Zk a b x0 y0 m).snd =
      (m : K) * (3 * (Bk a b x0 y0 m).fst ^ 2 + a) := by
    have h0 : (Zk a b x0 y0 m).fst *
        (2 * y0 * (Zk a b x0 y0 m).snd - (m : K) * (3 * (Bk a b x0 y0 m).fst ^ 2 + a)) = 0 := by
      linear_combination y0 * hcurveS_snd + (3 * (Bk a b x0 y0 m).fst ^ 2 + a) * hDk
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hηne)
  have hek2p2 : 2 * y0 * (Zk a b x0 y0 2).snd =
      2 * (3 * (Bk a b x0 y0 2).fst ^ 2 + a) := by
    have h0 : (Zk a b x0 y0 2).fst *
        (2 * y0 * (Zk a b x0 y0 2).snd - 2 * (3 * (Bk a b x0 y0 2).fst ^ 2 + a)) = 0 := by
      linear_combination y0 * hcurve2_snd + (3 * (Bk a b x0 y0 2).fst ^ 2 + a) * hD2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hη2ne)
  have hH : lam.fst * ((Zk a b x0 y0 2).fst + (Zk a b x0 y0 m).fst) =
      (Bk a b x0 y0 2).fst ^ 2 + (Bk a b x0 y0 2).fst * (Bk a b x0 y0 m).fst +
        (Bk a b x0 y0 m).fst ^ 2 + a := by
    have h0 : ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst) *
        (lam.fst * ((Zk a b x0 y0 2).fst + (Zk a b x0 y0 m).fst) -
          ((Bk a b x0 y0 2).fst ^ 2 + (Bk a b x0 y0 2).fst * (Bk a b x0 y0 m).fst +
            (Bk a b x0 y0 m).fst ^ 2 + a)) = 0 := by
      linear_combination ((Zk a b x0 y0 2).fst + (Zk a b x0 y0 m).fst) * hslope0 +
        hcurveK2 - hcurveK
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hξ)
  have hgoal : 2 * ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst) *
      ((lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 2).snd * y0 -
        ((m + 2 : ℕ) : K) * (lam * (Bk a b x0 y0 m -
          (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 2)) - Zk a b x0 y0 m).fst) = 0 := by
    simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, smul_eq_mul,
      op_smul_eq_smul, Nat.cast_add, Nat.cast_one]
    linear_combination
      (-4 * (Bk a b x0 y0 m).fst + 4 * (Bk a b x0 y0 2).fst + 4 * lam.fst ^ 2 +
        2 * (m : K) * lam.fst ^ 2) * hslope0 +
        (4 * lam.fst * y0) * hslopeSnd +
        (2 * (Bk a b x0 y0 m).fst - 2 * (Bk a b x0 y0 2).fst + 4 * lam.fst ^ 2) * hDk +
        (2 * (Bk a b x0 y0 m).fst - 2 * (Bk a b x0 y0 2).fst - 4 * lam.fst ^ 2) * hD2 +
        (-2 * lam.fst) * hek2p +
        (2 * lam.fst) * hek2p2 +
        (-4 * lam.fst + 2 * (m : K) * lam.fst) * hH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left (mul_ne_zero h2ne hξ))


end ChordStep

section Assembly

variable {K : Type*} [Field K] {a b x0 y0 : K}

lemma Qseq_one : Qseq a b x0 y0 1 = (xS x0, yS a x0 y0) := rfl

lemma Qseq_two : Qseq a b x0 y0 2 =
    (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0,
      lamT_dn a x0 y0 * (xS x0 - (lamT_dn a x0 y0 ^ 2 - xS x0 - xS x0)) - yS a x0 y0) := rfl

lemma Qseq_succ3 (n : ℕ) : Qseq a b x0 y0 (n + 3) =
    (let Q := Qseq a b x0 y0 (n + 2)
     let lam := (yS a x0 y0 - Q.2) * (xS x0 - Q.1)⁻¹
     (lam ^ 2 - Q.1 - xS x0, lam * (Q.1 - (lam ^ 2 - Q.1 - xS x0)) - Q.2)) := rfl

set_option maxHeartbeats 3200000 in
lemma triple_all (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {ell : ℕ} (hell5 : 5 ≤ ell) (hellodd : Odd ell)
    (hψne : ∀ j : ℤ, ¬((ell : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    (k : ℕ) (hk1 : 1 ≤ k) (hkell : k ≤ ell - 1) :
    Triple a b x0 y0 k (Qseq a b x0 y0 k).1 (Qseq a b x0 y0 k).2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk1' : k = 1
    · subst hk1'
      rw [Qseq_one]
      exact triple_one heq h2y
    by_cases hk2' : k = 2
    · subst hk2'
      rw [Qseq_two]
      exact triple_two heq h2y
    have hk3 : 3 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have hmell : m + 1 ≤ ell - 1 := hkell
    have hmlt : m < ell :=
      lt_of_le_of_lt (Nat.le_of_succ_le hkell) (Nat.sub_lt (by omega) one_pos)
    have hmp1lt : m + 1 < ell :=
      lt_of_le_of_lt hkell (Nat.sub_lt (by omega) one_pos)
    have hmpos : 0 < m := (by norm_num : (0 : ℕ) < 2).trans_le hm2
    have hm1pos : 0 < m - 1 :=
      Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hm2)
    have hm1lt : m - 1 < ell := lt_of_le_of_lt (Nat.sub_le m 1) hmlt
    have hTm : Triple a b x0 y0 m (Qseq a b x0 y0 m).1 (Qseq a b x0 y0 m).2 :=
      ih m (Nat.lt_succ_self m) (one_le_two.trans hm2) (Nat.le_of_succ_le hkell)
    have hTp : Triple a b x0 y0 (m - 1) (Qseq a b x0 y0 (m - 1)).1 (Qseq a b x0 y0 (m - 1)).2 :=
      ih (m - 1) (lt_of_le_of_lt (Nat.sub_le m 1) (Nat.lt_succ_self m)) hm1pos
        ((Nat.sub_le m 1).trans (Nat.le_of_succ_le hkell))
    obtain ⟨hTm1, hTm2, hTmcurve, hTminv⟩ := hTm
    obtain ⟨hTp1, hTp2, hTpcurve, hTpinv⟩ := hTp
    -- ψ-nonvanishing facts
    have hpsi_nat : ∀ t : ℕ, 0 < t → t < ell →
        ((shortCurve a b).ψ (t : ℤ)).evalEval x0 y0 ≠ 0 := by
      intro t ht0 htell
      apply hψne
      intro hd
      have hd' : ell ∣ t := by exact_mod_cast hd
      exact absurd hd' (Nat.not_dvd_of_pos_of_lt ht0 htell)
    have hψm : ((shortCurve a b).ψ (m : ℤ)).evalEval x0 y0 ≠ 0 :=
      hpsi_nat m hmpos hmlt
    have hψp1 : ((shortCurve a b).ψ ((m : ℤ) + 1)).evalEval x0 y0 ≠ 0 := by
      have h := hpsi_nat (m + 1) (Nat.succ_pos m) hmp1lt
      push_cast at h
      exact h
    have hψm1 : ((shortCurve a b).ψ ((m : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
      have h := hpsi_nat (m - 1) hm1pos hm1lt
      have e : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
        rw [Nat.cast_sub (one_le_two.trans hm2)]
        norm_num
      rw [e] at h
      exact h
    have hψ2m : ((shortCurve a b).ψ (2 * (m : ℤ))).evalEval x0 y0 ≠ 0 := by
      apply hψne
      intro hd
      have hd' : ell ∣ 2 * m := by exact_mod_cast hd
      obtain ⟨c, hc⟩ := hd'
      have hcpos : 0 < c := by
        by_contra hc0
        push_neg at hc0
        interval_cases c
        simp at hc
        omega
      have hclt : c < 2 := by
        by_contra hc2
        push_neg at hc2
        have hlt : ell * c < ell * 2 := by
          rw [← hc]
          omega
        have hge : ell * 2 ≤ ell * c := Nat.mul_le_mul_left ell hc2
        omega
      interval_cases c
      obtain ⟨t, ht⟩ := hellodd
      omega
    -- the new point in explicit form
    have hQnew1 : (Qseq a b x0 y0 (m + 1)).1 =
        ((yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 -
          (Qseq a b x0 y0 m).1 - xS x0 := by
      have h1 := Qseq_succ3 (a := a) (b := b) (x0 := x0) (y0 := y0) (m - 2)
      rw [show (m - 2) + 3 = m + 1 by omega, show (m - 2) + 2 = m by omega] at h1
      rw [h1]
    have hQnew2 : (Qseq a b x0 y0 (m + 1)).2 =
        ((yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
          ((Qseq a b x0 y0 m).1 -
            (((yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 -
              (Qseq a b x0 y0 m).1 - xS x0)) - (Qseq a b x0 y0 m).2 := by
      have h1 := Qseq_succ3 (a := a) (b := b) (x0 := x0) (y0 := y0) (m - 2)
      rw [show (m - 2) + 3 = m + 1 by omega, show (m - 2) + 2 = m by omega] at h1
      rw [h1]
    -- slope of the previous chord/tangent step
    have hdiffm_ne : (xS x0 - (Qseq a b x0 y0 m).1).fst ≠ 0 := by
      rw [TrivSqZeroExt.fst_sub, xS_fst, hTm1]
      have h := Bk_sub_fst_ne heq h2y hψm1 hψm hψp1
      rwa [TrivSqZeroExt.fst_sub, xS_fst] at h
    obtain ⟨lamP, hslopeP, hx3P, hy3P⟩ :
        ∃ lamP : K[ε], lamP * ((Qseq a b x0 y0 (m - 1)).1 - xS x0) =
            (Qseq a b x0 y0 (m - 1)).2 - yS a x0 y0 ∧
          lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1 = (Qseq a b x0 y0 m).1 ∧
          lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) - yS a x0 y0 =
            (Qseq a b x0 y0 m).2 := by
      by_cases hm2' : m = 2
      · subst hm2'
        refine ⟨lamT_dn a x0 y0, ?_, ?_, ?_⟩
        · simp [Qseq_one]
        · simp [Qseq_one, Qseq_two]
        · simp [Qseq_one, Qseq_two]
      · have hm3 : 3 ≤ m := by omega
        have hQm1 : (Qseq a b x0 y0 m).1 =
            ((yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
              (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹) ^ 2 -
              (Qseq a b x0 y0 (m - 1)).1 - xS x0 := by
          have h1 := Qseq_succ3 (a := a) (b := b) (x0 := x0) (y0 := y0) (m - 3)
          rw [show (m - 3) + 3 = m by omega, show (m - 3) + 2 = m - 1 by omega] at h1
          rw [h1]
        have hQm2 : (Qseq a b x0 y0 m).2 =
            ((yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
              (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹) *
              ((Qseq a b x0 y0 (m - 1)).1 -
                (((yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
                  (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹) ^ 2 -
                  (Qseq a b x0 y0 (m - 1)).1 - xS x0)) - (Qseq a b x0 y0 (m - 1)).2 := by
          have h1 := Qseq_succ3 (a := a) (b := b) (x0 := x0) (y0 := y0) (m - 3)
          rw [show (m - 3) + 3 = m by omega, show (m - 3) + 2 = m - 1 by omega] at h1
          rw [h1]
        have hdiffp_ne : (xS x0 - (Qseq a b x0 y0 (m - 1)).1).fst ≠ 0 := by
          rw [TrivSqZeroExt.fst_sub, xS_fst]
          have h := Bk_sub_fst_ne heq h2y (k := m - 1)
            (by
              have e : (((m - 1 : ℕ)) : ℤ) - 1 = (((m - 2 : ℕ)) : ℤ) := by
                rw [Nat.cast_sub (one_le_two.trans hm2), Nat.cast_sub (by omega : 2 ≤ m)]
                norm_num
                ring
              rw [e]
              exact hpsi_nat (m - 2)
                (Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hm3))
                (lt_of_le_of_lt (Nat.sub_le m 2) hmlt))
            (hpsi_nat (m - 1) hm1pos hm1lt)
            (by
              have e : (((m - 1 : ℕ)) : ℤ) + 1 = (m : ℤ) := by
                rw [Nat.cast_sub (one_le_two.trans hm2)]
                norm_num
              rw [e]
              exact hψm)
          rw [TrivSqZeroExt.fst_sub, xS_fst, ← hTp1] at h
          exact h
        have h1 : ((yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
              (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹) *
            (xS x0 - (Qseq a b x0 y0 (m - 1)).1) =
            yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2 := by
          calc ((yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
                (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹) *
              (xS x0 - (Qseq a b x0 y0 (m - 1)).1)
              = (yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
                  ((xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹ *
                    (xS x0 - (Qseq a b x0 y0 (m - 1)).1)) := by ring
            _ = yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2 := by
                rw [TrivSqZeroExt.inv_mul_cancel hdiffp_ne]; ring
        refine ⟨(yS a x0 y0 - (Qseq a b x0 y0 (m - 1)).2) *
          (xS x0 - (Qseq a b x0 y0 (m - 1)).1)⁻¹, ?_, ?_, ?_⟩
        · linear_combination -h1
        · rw [hQm1]; ring
        · rw [hQm2]; linear_combination h1
    -- subtraction consistency: `Qm - Q1 = Qp`
    have hdiffm1_ne : ((Qseq a b x0 y0 m).1 - xS x0).fst ≠ 0 := by
      rw [TrivSqZeroExt.fst_sub, xS_fst]
      have h : x0 - ((Qseq a b x0 y0 m).1).fst ≠ 0 := by
        have h0 := hdiffm_ne
        rwa [TrivSqZeroExt.fst_sub, xS_fst] at h0
      intro hz
      apply h
      linear_combination -hz
    have hu : ((lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1) - xS x0) *
        (((Qseq a b x0 y0 m).1 - xS x0)⁻¹) = 1 := by
      rw [hx3P]
      exact TrivSqZeroExt.mul_inv_cancel hdiffm1_ne
    obtain ⟨hx2eq, -⟩ := curve_sub_consistency (x₁ := xS x0) (y₁ := yS a x0 y0)
      (xq := (Qseq a b x0 y0 (m - 1)).1) (yq := (Qseq a b x0 y0 (m - 1)).2)
      (lam := lamP) (u := ((Qseq a b x0 y0 m).1 - xS x0)⁻¹) hslopeP hu
    -- identify the second slope with `lamMinus`
    have hlam2eq : ((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
          yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹) =
        (-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ := by
      have hinv1 : (xS x0 - (Qseq a b x0 y0 m).1) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ = 1 :=
        TrivSqZeroExt.mul_inv_cancel hdiffm_ne
      have hinv2 : (((Qseq a b x0 y0 m).1 - xS x0)⁻¹) * ((Qseq a b x0 y0 m).1 - xS x0) = 1 :=
        TrivSqZeroExt.inv_mul_cancel hdiffm1_ne
      have hA : (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
            yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)) *
          (xS x0 - (Qseq a b x0 y0 m).1) = -yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
        calc (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
              yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)) *
            (xS x0 - (Qseq a b x0 y0 m).1)
            = -(((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
                yS a x0 y0) + yS a x0 y0) *
              ((((Qseq a b x0 y0 m).1 - xS x0)⁻¹) * ((Qseq a b x0 y0 m).1 - xS x0))) := by ring
          _ = -yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
              rw [hinv2, hy3P]; ring
      have hB : ((-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
          (xS x0 - (Qseq a b x0 y0 m).1) = -yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
        calc ((-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
            (xS x0 - (Qseq a b x0 y0 m).1)
            = (-yS a x0 y0 - (Qseq a b x0 y0 m).2) *
                ((xS x0 - (Qseq a b x0 y0 m).1)⁻¹ * (xS x0 - (Qseq a b x0 y0 m).1)) := by ring
          _ = -yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
              rw [TrivSqZeroExt.inv_mul_cancel hdiffm_ne]; ring
      have hmul : (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
            yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)) *
          (xS x0 - (Qseq a b x0 y0 m).1) =
        ((-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
          (xS x0 - (Qseq a b x0 y0 m).1) := by
        rw [hA, hB]
      calc ((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
            yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)
          = ((((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
              yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)) *
            (xS x0 - (Qseq a b x0 y0 m).1)) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ := by
            linear_combination -((((lamP * (xS x0 -
              (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) - yS a x0 y0) + yS a x0 y0) *
              (((Qseq a b x0 y0 m).1 - xS x0)⁻¹))) * hinv1
        _ = (((-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
            (xS x0 - (Qseq a b x0 y0 m).1)) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ := by
            rw [hmul]
        _ = (-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ := by
            linear_combination ((-yS a x0 y0 - (Qseq a b x0 y0 m).2) *
              (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) * hinv1
    have hQp1 : (Qseq a b x0 y0 (m - 1)).1 =
        ((-yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 -
          (Qseq a b x0 y0 m).1 - xS x0 := by
      have h := hx2eq
      change (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1)) -
            yS a x0 y0) + yS a x0 y0) * (((Qseq a b x0 y0 m).1 - xS x0)⁻¹)) ^ 2 -
          (lamP ^ 2 - xS x0 - (Qseq a b x0 y0 (m - 1)).1) - xS x0 =
        (Qseq a b x0 y0 (m - 1)).1 at h
      rw [hlam2eq, hx3P] at h
      exact h.symm
    -- (a) x-coordinate identification
    have hBk_rec := Bk_recurrence heq h2y (k := m) (by omega) hψm1 hψp1
    have hRHS : -4 * yS a x0 y0 * (Qseq a b x0 y0 m).2 *
          ((xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 =
        -(WS a b x0 y0 (2 * (m : ℤ)) * WS a b x0 y0 2) *
          ((WS a b x0 y0 ((m : ℤ) + 1)) ^ 2)⁻¹ * ((WS a b x0 y0 ((m : ℤ) - 1)) ^ 2)⁻¹ := by
      have ht2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
      have hinv2S : (2 : K[ε]) * (2 : K[ε])⁻¹ = 1 :=
        TrivSqZeroExt.mul_inv_cancel (by rw [two_fst_dn]; exact h2ne)
      have hinv_m : WS a b x0 y0 (m : ℤ) * (WS a b x0 y0 (m : ℤ))⁻¹ = 1 :=
        TrivSqZeroExt.mul_inv_cancel (by rw [WS_fst]; exact hψm)
      have hyS2 : yS a x0 y0 = WS a b x0 y0 2 * (2 : K[ε])⁻¹ := by
        rw [ht2]
        linear_combination -(yS a x0 y0) * hinv2S
      have hsubm : xS x0 - (Qseq a b x0 y0 m).1 =
          WS a b x0 y0 ((m : ℤ) + 1) * WS a b x0 y0 ((m : ℤ) - 1) *
            ((WS a b x0 y0 (m : ℤ)) ^ 2)⁻¹ := by
        rw [hTm1, Bk_eq heq h2y hψm]
        ring
      have hsubm_inv : (xS x0 - (Qseq a b x0 y0 m).1)⁻¹ =
          (WS a b x0 y0 (m : ℤ)) ^ 2 *
            (WS a b x0 y0 ((m : ℤ) + 1) * WS a b x0 y0 ((m : ℤ) - 1))⁻¹ := by
        rw [hsubm, TrivSqZeroExt.mul_inv_rev,
          TrivSqZeroExt.inv_inv (by
            rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψm)]
      rw [hTm2, hyS2, hsubm_inv]
      have hZkform : Zk a b x0 y0 m =
          WS a b x0 y0 (2 * (m : ℤ)) * (2 * (WS a b x0 y0 (m : ℤ)) ^ 4)⁻¹ := rfl
      have hinvpow : ∀ (z : K[ε]) (n : ℕ), (z ^ n)⁻¹ = (z⁻¹) ^ n := by
        intro z n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', TrivSqZeroExt.mul_inv_rev, ih, pow_succ']
            exact mul_comm _ _
      rw [hZkform, TrivSqZeroExt.mul_inv_rev, hinvpow, hinvpow, hinvpow, mul_pow,
        TrivSqZeroExt.mul_inv_rev]
      linear_combination
        (-(WS a b x0 y0 (2 * (m : ℤ)) * WS a b x0 y0 2 *
          ((WS a b x0 y0 ((m : ℤ) + 1))⁻¹) ^ 2 * ((WS a b x0 y0 ((m : ℤ) - 1))⁻¹) ^ 2 *
          (2 * (2 : K[ε])⁻¹ + 1) * (WS a b x0 y0 (m : ℤ) * (WS a b x0 y0 (m : ℤ))⁻¹) ^ 4)) *
          hinv2S +
        (-(WS a b x0 y0 (2 * (m : ℤ)) * WS a b x0 y0 2 *
          ((WS a b x0 y0 ((m : ℤ) + 1))⁻¹) ^ 2 * ((WS a b x0 y0 ((m : ℤ) - 1))⁻¹) ^ 2 *
          ((WS a b x0 y0 (m : ℤ) * (WS a b x0 y0 (m : ℤ))⁻¹) ^ 3 +
            (WS a b x0 y0 (m : ℤ) * (WS a b x0 y0 (m : ℤ))⁻¹) ^ 2 +
            (WS a b x0 y0 (m : ℤ) * (WS a b x0 y0 (m : ℤ))⁻¹) + 1))) * hinv_m
    have ha : (Qseq a b x0 y0 (m + 1)).1 = Bk a b x0 y0 (m + 1) := by
      have hA : (Qseq a b x0 y0 (m + 1)).1 - (Qseq a b x0 y0 (m - 1)).1 =
          -4 * yS a x0 y0 * (Qseq a b x0 y0 m).2 *
            ((xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 := by
        rw [hQnew1, hQp1]
        ring
      have hdiff : (Qseq a b x0 y0 (m + 1)).1 - Bk a b x0 y0 (m - 1) =
          Bk a b x0 y0 (m + 1) - Bk a b x0 y0 (m - 1) := by
        calc (Qseq a b x0 y0 (m + 1)).1 - Bk a b x0 y0 (m - 1)
            = (Qseq a b x0 y0 (m + 1)).1 - (Qseq a b x0 y0 (m - 1)).1 := by rw [hTp1]
          _ = -4 * yS a x0 y0 * (Qseq a b x0 y0 m).2 *
                ((xS x0 - (Qseq a b x0 y0 m).1)⁻¹) ^ 2 := hA
          _ = -(WS a b x0 y0 (2 * (m : ℤ)) * WS a b x0 y0 2) *
                ((WS a b x0 y0 ((m : ℤ) + 1)) ^ 2)⁻¹ *
                ((WS a b x0 y0 ((m : ℤ) - 1)) ^ 2)⁻¹ := hRHS
          _ = Bk a b x0 y0 (m + 1) - Bk a b x0 y0 (m - 1) := hBk_rec.symm
      exact sub_left_inj.mp hdiff
    -- slope relation for the new step
    have hslope_new : ((yS a x0 y0 - (Qseq a b x0 y0 m).2) *
          (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) * (xS x0 - (Qseq a b x0 y0 m).1) =
        yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
      calc ((yS a x0 y0 - (Qseq a b x0 y0 m).2) * (xS x0 - (Qseq a b x0 y0 m).1)⁻¹) *
            (xS x0 - (Qseq a b x0 y0 m).1)
          = (yS a x0 y0 - (Qseq a b x0 y0 m).2) *
              ((xS x0 - (Qseq a b x0 y0 m).1)⁻¹ * (xS x0 - (Qseq a b x0 y0 m).1)) := by ring
        _ = yS a x0 y0 - (Qseq a b x0 y0 m).2 := by
            rw [TrivSqZeroExt.inv_mul_cancel hdiffm_ne]; ring
    -- (b) y-coordinate identification
    have hlam2Bk : ((yS a x0 y0 - Zk a b x0 y0 m) *
          (xS x0 - Bk a b x0 y0 m)⁻¹) ^ 2 - Bk a b x0 y0 m - xS x0 =
        Bk a b x0 y0 (m + 1) := by
      have h := ha
      rw [hQnew1, hTm1, hTm2] at h
      exact h
    have hb : (Qseq a b x0 y0 (m + 1)).2 = Zk a b x0 y0 (m + 1) := by
      rw [hQnew2, hTm1, hTm2, hlam2Bk]
      exact y_step heq h2y hm2 hψm1 hψm hψp1
    -- (c) curve equation
    have hcurve_new : (Qseq a b x0 y0 (m + 1)).2 ^ 2 =
        (Qseq a b x0 y0 (m + 1)).1 ^ 3 + inl a * (Qseq a b x0 y0 (m + 1)).1 + inl b := by
      rw [hQnew1, hQnew2]
      have h1 : (Qseq a b x0 y0 m).2 ^ 2 =
          (Qseq a b x0 y0 m).1 ^ 3 + inl a * (Qseq a b x0 y0 m).1 + inl b := hTmcurve
      have h2 : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
      exact curve_add_chord h1 h2 hslope_new
        (TrivSqZeroExt.mul_inv_cancel hdiffm_ne)
    -- (d) invariant
    have hinv_new : (Qseq a b x0 y0 (m + 1)).1.snd * y0 =
        (((m + 1 : ℕ)) : K) * (Qseq a b x0 y0 (m + 1)).2.fst := by
      rw [hQnew1, hQnew2, hTm1, hTm2]
      exact invariant_step heq h2y h2ne hψm1 hψm hψp1 hψ2m
        (by rwa [hTm1, hTm2] at hTminv)
        (by rwa [hTm1, hTm2] at hTmcurve)
        (by rwa [hTm1, hTm2] at hslope_new)
    exact ⟨ha, hb, hcurve_new, hinv_new⟩

end Assembly

section Separability

variable {K : Type*} [Field K] [IsAlgClosed K] {a b x0 : K} {ell : ℕ}

lemma odd_cast_ne_even (hell5 : 5 ≤ ell) (hellprime : ell.Prime) :
    ¬Even ((ell : ℤ)) := by
  obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
  rw [ht]
  push_cast
  exact Int.not_even_iff_odd.mpr ⟨(t : ℤ), by ring⟩

lemma odd_cast_ne_even_of_odd (hellodd : Odd ell) :
    ¬Even ((ell : ℤ)) := by
  obtain ⟨t, ht⟩ := hellodd
  rw [ht]
  push_cast
  exact Int.not_even_iff_odd.mpr ⟨(t : ℤ), by ring⟩

lemma preΨ_ell_deriv_ne_zero (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hx0 : ((shortCurve a b).preΨ (ell : ℤ)).eval x0 = 0) :
    ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 ≠ 0 := by
  obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
  set y0 : K := shortY0 a b x0 with hy0def
  have heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b := shortY0_sq x0
  have hΨ2ne : ((shortCurve a b).Ψ₂Sq).eval x0 ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (ell : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx0
  have hy0ne : y0 ≠ 0 := by
    intro hz
    apply hΨ2ne
    rw [shortCurve_Ψ₂Sq_eval, ← heq, hz]
    simp
  have h2y : (2 : K) * y0 ≠ 0 := mul_ne_zero h2 hy0ne
  have hns : (shortCurve a b).toAffine.Nonsingular x0 y0 :=
    short_nonsingular_of_sq_eq hΔ heq
  have hψell : ((shortCurve a b).ψ (ell : ℤ)).evalEval x0 y0 = 0 := by
    rw [short_ψ_evalEval a b heq, if_neg (odd_cast_ne_even hell5 hellprime), hx0]
    simp
  have hellP0 : (ell : ℤ) • shortP a b x0 y0 hns = 0 :=
    (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψell
  have hP0ne : shortP a b x0 y0 hns ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hord : addOrderOf (shortP a b x0 y0 hns) = ell := by
    have h1 : (ell : ℕ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast hellP0
    have h2dvd : addOrderOf (shortP a b x0 y0 hns) ∣ ell :=
      addOrderOf_dvd_of_nsmul_eq_zero h1
    rcases (Nat.dvd_prime hellprime).mp h2dvd with h | h
    · exfalso
      have h1 := addOrderOf_nsmul_eq_zero (shortP a b x0 y0 hns)
      rw [h] at h1
      simp at h1
      exact hP0ne h1
    · exact h
  have hψne : ∀ j : ℤ, ¬((ell : ℤ) ∣ j) →
      ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0 := by
    intro j hj hψ0
    apply hj
    have hjP : j • shortP a b x0 y0 hns = 0 :=
      (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψ0
    have hz : (j.natAbs) • shortP a b x0 y0 hns = 0 := by
      rcases le_total (0 : ℤ) j with hj0 | hj0
      · have e : (((j.natAbs : ℕ)) : ℤ) = j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e]; exact hjP
        exact_mod_cast h2
      · have e : (((j.natAbs : ℕ)) : ℤ) = -j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e, neg_zsmul, hjP, neg_zero]
        exact_mod_cast h2
    have hdvd : ell ∣ j.natAbs := by
      rw [← hord]
      exact addOrderOf_dvd_of_nsmul_eq_zero hz
    have hdvdZ : ((ell : ℤ)) ∣ ((j.natAbs : ℤ)) := by exact_mod_cast hdvd
    rw [Int.natCast_natAbs] at hdvdZ
    rcases abs_choice j with h' | h' <;> rw [h'] at hdvdZ
    · exact hdvdZ
    · exact dvd_neg.mp hdvdZ
  -- tangent invariant at `ell - 1`
  have hTall := triple_all (a := a) (b := b) (x0 := x0) (y0 := y0) heq h2y h2
    hell5 (hellprime.odd_of_ne_two (by omega)) hψne (ell - 1) (by omega) (le_refl _)
  obtain ⟨hTm1, hTm2, -, hTminv⟩ := hTall
  -- `fst (Zk (ell-1)) = -y0` via BSDState
  have hfstZ : (Zk a b x0 y0 (ell - 1)).fst = -y0 := by
    have hψb : ∀ k : ℕ, 1 ≤ k → k ≤ ell - 1 →
        ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0 := by
      intro k hk1 hkell'
      apply hψne
      intro hd
      have hd' : ell ∣ k := by exact_mod_cast hd
      have hle : ell ≤ k := Nat.le_of_dvd (by omega) hd'
      omega
    obtain ⟨xn, yn, hn, hPeqn, -, hyn⟩ :=
      BSDState_bounded a b hns h2y (by omega : 1 ≤ ell - 1) hψb
    have hneg : (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns = -shortP a b x0 y0 hns := by
      have hsum : (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns = 0 := by
        have e : (((ell - 1 : ℕ)) : ℤ) + 1 = (ell : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ ell)]
          norm_num
        calc (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns
            = ((((ell - 1 : ℕ)) : ℤ) + 1) • shortP a b x0 y0 hns := by
              rw [add_zsmul, one_zsmul]
          _ = 0 := by rw [e]; exact hellP0
      exact eq_neg_of_add_eq_zero_left hsum
    have hyn_eq : yn = -y0 := by
      have h1 : yCoord a b ((((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns) = yn := by
        rw [hPeqn]
        rfl
      rw [hneg] at h1
      have h2 : yCoord a b (-shortP a b x0 y0 hns) = -y0 := by
        show yCoord a b (-WeierstrassCurve.Affine.Point.some hns) = -y0
        rw [WeierstrassCurve.Affine.Point.neg_some]
        show (shortCurve a b).toAffine.negY x0 y0 = -y0
        simp [shortCurve, WeierstrassCurve.Affine.negY]
      rw [h2] at h1
      exact h1.symm
    rw [Zk_fst]
    have hcast : ((ell - 1 : ℕ) : ℤ) = (ell : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    rw [hcast] at hyn ⊢
    have hyW : -y0 = ((shortCurve a b).ψ (2 * ((ell : ℤ) - 1))).evalEval x0 y0 /
        (2 * (((shortCurve a b).ψ ((ell : ℤ) - 1)).evalEval x0 y0) ^ 4) := by
      rw [← hyn_eq]
      exact hyn
    rw [← div_eq_mul_inv]
    exact hyW.symm
  -- polynomial side: `snd (Bk (ell-1))`
  have hψm1ne : ((shortCurve a b).ψ (((ell - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have hd' : ell ∣ ell - 1 := by exact_mod_cast hd
    have hle : ell ≤ ell - 1 := Nat.le_of_dvd (by omega) hd'
    omega
  have hΨSqne : (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ))).fst ≠ 0 := by
    rw [aeval_xS_fst]
    have heq' : (shortCurve a b).toAffine.Equation x0 y0 := by
      rw [Affine.equation_iff]
      simp [shortCurve, heq]
    rw [← ψ_sq_evalEval_eq_ΨSq_eval heq']
    exact pow_ne_zero 2 hψm1ne
  have hinvΨSq : aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)) *
      (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)))⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel hΨSqne
  have hBk_eq : Bk a b x0 y0 (ell - 1) =
      xS x0 - preS a b x0 (ell : ℤ) * preS a b x0 (((ell - 2 : ℕ)) : ℤ) *
        (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)))⁻¹ := by
    have hj1 : (((ell - 1 : ℕ)) : ℤ) + 1 = (ell : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    have hj2 : (((ell - 1 : ℕ)) : ℤ) - 1 = (((ell - 2 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell), Nat.cast_sub (by omega : 2 ≤ ell)]
      norm_num
      ring
    have hEven : Even (((ell - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
      have : ell = 2 * t + 1 := ht
      rw [this]
      push_cast
      refine ⟨(t : ℤ), by ring⟩
    unfold Bk
    rw [ΦS_eq, hj1, hj2, if_pos hEven]
    linear_combination (xS x0) * hinvΨSq
  have hsndBk : (Bk a b x0 y0 (ell - 1)).snd =
      1 - ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹ := by
    rw [hBk_eq]
    have hfste : (preS a b x0 (ell : ℤ)).fst = 0 := by
      rw [preS, aeval_xS_fst]
      exact hx0
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inv, xS_snd, hfste, mul_zero, zero_mul, add_zero, zero_add,
      smul_eq_mul, op_smul_eq_smul]
    rw [preS, preS, aeval_xS_snd, aeval_xS_fst, aeval_xS_fst]
    ring
  -- conclude
  have hinv_eq : (Bk a b x0 y0 (ell - 1)).snd * y0 =
      (((ell - 1 : ℕ)) : K) * (-y0) := by
    have h := hTminv
    rw [hTm1, hTm2, hfstZ] at h
    exact h
  rw [hsndBk] at hinv_eq
  have hellK : (((ell - 1 : ℕ)) : K) = ((ell : ℤ) : K) - 1 := by
    have e1 : (((ell - 1 : ℕ)) : K) = (ell : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    rw [e1]
    simp
  rw [hellK] at hinv_eq
  have hX : ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹ =
      ((ell : ℤ) : K) := by
    have h1 : (1 - ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
          ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
          (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹) =
        -(((ell : ℤ) : K) - 1) := by
      apply mul_left_cancel₀ hy0ne
      linear_combination hinv_eq
    linear_combination -h1
  intro hD0
  rw [hD0] at hX
  simp at hX
  exact hell0 (by exact_mod_cast hX.symm)

lemma preΨ_odd_deriv_ne_zero_of_minimal (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellodd : Odd ell) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hx0 : ((shortCurve a b).preΨ (ell : ℤ)).eval x0 = 0)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < ell →
      ((shortCurve a b).ψ (k : ℤ)).evalEval x0 (shortY0 a b x0) ≠ 0) :
    ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 ≠ 0 := by
  have hellodd_copy := hellodd
  obtain ⟨t, ht⟩ := hellodd
  set y0 : K := shortY0 a b x0 with hy0def
  have heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b := shortY0_sq x0
  have hΨ2ne : ((shortCurve a b).Ψ₂Sq).eval x0 ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (ell : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx0
  have hy0ne : y0 ≠ 0 := by
    intro hz
    apply hΨ2ne
    rw [shortCurve_Ψ₂Sq_eval, ← heq, hz]
    simp
  have h2y : (2 : K) * y0 ≠ 0 := mul_ne_zero h2 hy0ne
  have hns : (shortCurve a b).toAffine.Nonsingular x0 y0 :=
    short_nonsingular_of_sq_eq hΔ heq
  have hψell : ((shortCurve a b).ψ (ell : ℤ)).evalEval x0 y0 = 0 := by
    rw [short_ψ_evalEval a b heq, if_neg (odd_cast_ne_even_of_odd hellodd_copy), hx0]
    simp
  have hellP0 : (ell : ℤ) • shortP a b x0 y0 hns = 0 :=
    (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψell
  have hP0ne : shortP a b x0 y0 hns ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hord : addOrderOf (shortP a b x0 y0 hns) = ell :=
    orderOf_eq_of_minimal_ψ_root a b hns h2y (by omega) hψell hmin
  have hψne : ∀ j : ℤ, ¬((ell : ℤ) ∣ j) →
      ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0 := by
    intro j hj hψ0
    apply hj
    have hjP : j • shortP a b x0 y0 hns = 0 :=
      (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψ0
    have hz : (j.natAbs) • shortP a b x0 y0 hns = 0 := by
      rcases le_total (0 : ℤ) j with hj0 | hj0
      · have e : (((j.natAbs : ℕ)) : ℤ) = j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e]; exact hjP
        exact_mod_cast h2
      · have e : (((j.natAbs : ℕ)) : ℤ) = -j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e, neg_zsmul, hjP, neg_zero]
        exact_mod_cast h2
    have hdvd : ell ∣ j.natAbs := by
      rw [← hord]
      exact addOrderOf_dvd_of_nsmul_eq_zero hz
    have hdvdZ : ((ell : ℤ)) ∣ ((j.natAbs : ℤ)) := by exact_mod_cast hdvd
    rw [Int.natCast_natAbs] at hdvdZ
    rcases abs_choice j with h' | h' <;> rw [h'] at hdvdZ
    · exact hdvdZ
    · exact dvd_neg.mp hdvdZ
  -- tangent invariant at `ell - 1`
  have hTall := triple_all (a := a) (b := b) (x0 := x0) (y0 := y0) heq h2y h2
    hell5 hellodd_copy hψne (ell - 1) (by omega) (le_refl _)
  obtain ⟨hTm1, hTm2, -, hTminv⟩ := hTall
  -- `fst (Zk (ell-1)) = -y0` via BSDState
  have hfstZ : (Zk a b x0 y0 (ell - 1)).fst = -y0 := by
    have hψb : ∀ k : ℕ, 1 ≤ k → k ≤ ell - 1 →
        ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0 := by
      intro k hk1 hkell'
      apply hψne
      intro hd
      have hd' : ell ∣ k := by exact_mod_cast hd
      have hle : ell ≤ k := Nat.le_of_dvd (by omega) hd'
      omega
    obtain ⟨xn, yn, hn, hPeqn, -, hyn⟩ :=
      BSDState_bounded a b hns h2y (by omega : 1 ≤ ell - 1) hψb
    have hneg : (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns = -shortP a b x0 y0 hns := by
      have hsum : (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns = 0 := by
        have e : (((ell - 1 : ℕ)) : ℤ) + 1 = (ell : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ ell)]
          norm_num
        calc (((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns
            = ((((ell - 1 : ℕ)) : ℤ) + 1) • shortP a b x0 y0 hns := by
              rw [add_zsmul, one_zsmul]
          _ = 0 := by rw [e]; exact hellP0
      exact eq_neg_of_add_eq_zero_left hsum
    have hyn_eq : yn = -y0 := by
      have h1 : yCoord a b ((((ell - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns) = yn := by
        rw [hPeqn]
        rfl
      rw [hneg] at h1
      have h2 : yCoord a b (-shortP a b x0 y0 hns) = -y0 := by
        show yCoord a b (-WeierstrassCurve.Affine.Point.some hns) = -y0
        rw [WeierstrassCurve.Affine.Point.neg_some]
        show (shortCurve a b).toAffine.negY x0 y0 = -y0
        simp [shortCurve, WeierstrassCurve.Affine.negY]
      rw [h2] at h1
      exact h1.symm
    rw [Zk_fst]
    have hcast : ((ell - 1 : ℕ) : ℤ) = (ell : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    rw [hcast] at hyn ⊢
    have hyW : -y0 = ((shortCurve a b).ψ (2 * ((ell : ℤ) - 1))).evalEval x0 y0 /
        (2 * (((shortCurve a b).ψ ((ell : ℤ) - 1)).evalEval x0 y0) ^ 4) := by
      rw [← hyn_eq]
      exact hyn
    rw [← div_eq_mul_inv]
    exact hyW.symm
  -- polynomial side: `snd (Bk (ell-1))`
  have hψm1ne : ((shortCurve a b).ψ (((ell - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have hd' : ell ∣ ell - 1 := by exact_mod_cast hd
    have hle : ell ≤ ell - 1 := Nat.le_of_dvd (by omega) hd'
    omega
  have hΨSqne : (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ))).fst ≠ 0 := by
    rw [aeval_xS_fst]
    have heq' : (shortCurve a b).toAffine.Equation x0 y0 := by
      rw [Affine.equation_iff]
      simp [shortCurve, heq]
    rw [← ψ_sq_evalEval_eq_ΨSq_eval heq']
    exact pow_ne_zero 2 hψm1ne
  have hinvΨSq : aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)) *
      (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)))⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel hΨSqne
  have hBk_eq : Bk a b x0 y0 (ell - 1) =
      xS x0 - preS a b x0 (ell : ℤ) * preS a b x0 (((ell - 2 : ℕ)) : ℤ) *
        (aeval (xS x0) ((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)))⁻¹ := by
    have hj1 : (((ell - 1 : ℕ)) : ℤ) + 1 = (ell : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    have hj2 : (((ell - 1 : ℕ)) : ℤ) - 1 = (((ell - 2 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell), Nat.cast_sub (by omega : 2 ≤ ell)]
      norm_num
      ring
    have hEven : Even (((ell - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      obtain ⟨t, ht⟩ := hellodd_copy
      have : ell = 2 * t + 1 := ht
      rw [this]
      push_cast
      refine ⟨(t : ℤ), by ring⟩
    unfold Bk
    rw [ΦS_eq, hj1, hj2, if_pos hEven]
    linear_combination (xS x0) * hinvΨSq
  have hsndBk : (Bk a b x0 y0 (ell - 1)).snd =
      1 - ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹ := by
    rw [hBk_eq]
    have hfste : (preS a b x0 (ell : ℤ)).fst = 0 := by
      rw [preS, aeval_xS_fst]
      exact hx0
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inv, xS_snd, hfste, mul_zero, zero_mul, add_zero, zero_add,
      smul_eq_mul, op_smul_eq_smul]
    rw [preS, preS, aeval_xS_snd, aeval_xS_fst, aeval_xS_fst]
    ring
  -- conclude
  have hinv_eq : (Bk a b x0 y0 (ell - 1)).snd * y0 =
      (((ell - 1 : ℕ)) : K) * (-y0) := by
    have h := hTminv
    rw [hTm1, hTm2, hfstZ] at h
    exact h
  rw [hsndBk] at hinv_eq
  have hellK : (((ell - 1 : ℕ)) : K) = ((ell : ℤ) : K) - 1 := by
    have e1 : (((ell - 1 : ℕ)) : K) = (ell : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell)]
      norm_num
    rw [e1]
    simp
  rw [hellK] at hinv_eq
  have hX : ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹ =
      ((ell : ℤ) : K) := by
    have h1 : (1 - ((shortCurve a b).preΨ (ell : ℤ)).derivative.eval x0 *
          ((shortCurve a b).preΨ (((ell - 2 : ℕ)) : ℤ)).eval x0 *
          (((shortCurve a b).ΨSq (((ell - 1 : ℕ)) : ℤ)).eval x0)⁻¹) =
        -(((ell : ℤ) : K) - 1) := by
      apply mul_left_cancel₀ hy0ne
      linear_combination hinv_eq
    linear_combination -h1
  intro hD0
  rw [hD0] at hX
  simp at hX
  exact hell0 (by exact_mod_cast hX.symm)

lemma preΨ_ell_separable_short (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) :
    ((shortCurve a b).preΨ (ell : ℤ)).Separable := by
  classical
  have hp0 : (shortCurve a b).preΨ (ell : ℤ) ≠ 0 :=
    (shortCurve a b).preΨ_ne_zero hell0
  have hsplits : ((shortCurve a b).preΨ (ell : ℤ)).Splits := by
    have h := IsAlgClosed.splits_codomain (f := RingHom.id K)
      (p := (shortCurve a b).preΨ (ell : ℤ))
    simpa using h
  have hderiv_ne : ((shortCurve a b).preΨ (ell : ℤ)).derivative ≠ 0 := by
    intro hd0
    have hpos : 0 < ((shortCurve a b).preΨ (ell : ℤ)).natDegree :=
      (shortCurve a b).natDegree_preΨ_pos (by
        simp [Int.natAbs_natCast]
        omega) hell0
    have hcard : ((shortCurve a b).preΨ (ell : ℤ)).roots.card =
        ((shortCurve a b).preΨ (ell : ℤ)).natDegree :=
      (hsplits.natDegree_eq_card_roots).symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s :=
      ((shortCurve a b).preΨ (ell : ℤ)).roots) (by
        intro hr
        rw [hr, Multiset.card_zero] at hcard
        omega)
    have hx0 : ((shortCurve a b).preΨ (ell : ℤ)).eval x = 0 :=
      (mem_roots hp0).mp hx
    have hdz := preΨ_ell_deriv_ne_zero h2 hell5 hellprime hell0 hΔ hx0
    apply hdz
    rw [hd0]
    simp
  have hnodup : ((shortCurve a b).preΨ (ell : ℤ)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_cases hx0 : ((shortCurve a b).preΨ (ell : ℤ)).eval x = 0
    · have hle := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
        ((shortCurve a b).preΨ (ell : ℤ)) x hderiv_ne
      have hd0 : ((shortCurve a b).preΨ (ell : ℤ)).derivative.rootMultiplicity x = 0 :=
        rootMultiplicity_eq_zero (by
          show ¬((shortCurve a b).preΨ (ell : ℤ)).derivative.IsRoot x
          exact preΨ_ell_deriv_ne_zero h2 hell5 hellprime hell0 hΔ hx0)
      omega
    · rw [rootMultiplicity_eq_zero (show ¬((shortCurve a b).preΨ (ell : ℤ)).IsRoot x from hx0)]
      exact Nat.zero_le 1
  exact (Polynomial.nodup_roots_iff_of_splits hp0 hsplits).mp hnodup

end Separability

section CardEll

variable {K : Type*} [Field K] {a b : K} {ell : ℕ}

lemma short_ell_nsmul_eq_zero_of_preΨ_eval_eq_zero (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hΔ : (shortCurve a b).Δ ≠ 0)
    [(shortCurve a b).IsElliptic] {x eps : K}
    (heps : eps ^ 2 = x ^ 3 + a * x + b)
    (hx : ((shortCurve a b).preΨ (ell : ℤ)).eval x = 0)
    (h : (shortCurve a b).toAffine.Nonsingular x eps) :
    (ell : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
  obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
  have hΨ2 : ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (ell : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx
  rw [shortCurve_Ψ₂Sq_eval] at hΨ2
  have hepsne : eps ≠ 0 := by
    intro hz
    apply hΨ2
    rw [hz] at heps
    simp [← heps]
  have h2eps : (2 : K) * eps ≠ 0 := mul_ne_zero h2 hepsne
  have hψ : ((shortCurve a b).ψ (ell : ℤ)).evalEval x eps = 0 := by
    rw [short_ψ_evalEval a b heps, if_neg (odd_cast_ne_even hell5 hellprime), hx]
    simp
  have hz := (ψ_eq_zero_iff_zsmul_eq_zero a b h h2eps).mp hψ
  exact_mod_cast hz

lemma short_preΨ_ell_eval_eq_zero_of_mem_roots (hell0 : (((ell : ℤ)) : K) ≠ 0) {x : K}
    (hx : x ∈ ((shortCurve a b).preΨ (ell : ℤ)).roots.toFinset) :
    ((shortCurve a b).preΨ (ell : ℤ)).eval x = 0 := by
  have hne : (shortCurve a b).preΨ (ell : ℤ) ≠ 0 :=
    (shortCurve a b).preΨ_ne_zero hell0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne] at hx
  exact hx

section AlgClosedCard

variable [IsAlgClosed K]

lemma short_preΨ_ell_roots_card (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) :
    (((shortCurve a b).preΨ (ell : ℤ)).roots.toFinset).card = (ell ^ 2 - 1) / 2 := by
  have hsep : ((shortCurve a b).preΨ (ell : ℤ)).Separable :=
    preΨ_ell_separable_short h2 hell5 hellprime hell0 hΔ
  have hsplits : ((shortCurve a b).preΨ (ell : ℤ)).Splits := by
    have h := IsAlgClosed.splits_codomain (f := RingHom.id K)
      (p := (shortCurve a b).preΨ (ell : ℤ))
    simpa using h
  have hcard : ((shortCurve a b).preΨ (ell : ℤ)).roots.card =
      ((shortCurve a b).preΨ (ell : ℤ)).natDegree :=
    hsplits.natDegree_eq_card_roots.symm
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard,
    (shortCurve a b).natDegree_preΨ hell0]
  simp [Int.natAbs_natCast, odd_cast_ne_even hell5 hellprime]

lemma shortY0_ne_zero_preΨ_ell (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hΔ : (shortCurve a b).Δ ≠ 0) {x : K}
    (hx : ((shortCurve a b).preΨ (ell : ℤ)).eval x = 0) : shortY0 a b x ≠ 0 := by
  obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
  have hΨ2 : ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (ell : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx
  intro hz
  rw [shortCurve_Ψ₂Sq_eval, ← shortY0_sq, hz] at hΨ2
  simp at hΨ2

noncomputable def ellTorsionRev (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) [(shortCurve a b).IsElliptic] :
    Option (Σ s : {x // x ∈ ((shortCurve a b).preΨ (ell : ℤ)).roots.toFinset}, Bool) →
      {P : (shortCurve a b).toAffine.Point // (ell : ℕ) • P = 0} :=
  fun Q => match Q with
  | none => ⟨0, by simp⟩
  | some ⟨s, bf⟩ =>
    ⟨WeierstrassCurve.Affine.Point.some (x := s.1)
        (y := if bf then shortY0 a b s.1 else -shortY0 a b s.1) (by
      apply short_nonsingular_of_sq_eq hΔ
      by_cases hb : bf = true <;> simp [hb, shortY0_sq]), by
      have hs0 : ((shortCurve a b).preΨ (ell : ℤ)).eval s.1 = 0 :=
        short_preΨ_ell_eval_eq_zero_of_mem_roots hell0 s.2
      have heps : (if bf then shortY0 a b s.1 else -shortY0 a b s.1) ^ 2
          = s.1 ^ 3 + a * s.1 + b := by
        by_cases hb : bf = true <;> simp [hb, shortY0_sq]
      exact short_ell_nsmul_eq_zero_of_preΨ_eval_eq_zero h2 hell5 hellprime hΔ heps hs0 _⟩

theorem card_ell_torsion_short (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) :
    Nat.card {P : (shortCurve a b).toAffine.Point // (ell : ℕ) • P = 0} = ell ^ 2 := by
  classical
  obtain ⟨t, ht⟩ := hellprime.odd_of_ne_two (by omega)
  haveI : (shortCurve a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hbij : Function.Bijective (ellTorsionRev h2 hell5 hellprime hell0 hΔ) := by
    constructor
    · intro Q₁ Q₂ hab
      cases Q₁ with
      | none =>
        cases Q₂ with
        | none => rfl
        | some Q =>
          obtain ⟨s, bf⟩ := Q
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv.symm
      | some Q₁ =>
        cases Q₂ with
        | none =>
          obtain ⟨s, bf⟩ := Q₁
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv
        | some Q₂ =>
          obtain ⟨s1, bf1⟩ := Q₁
          obtain ⟨s2, bf2⟩ := Q₂
          have hv := congrArg Subtype.val hab
          simp only [ellTorsionRev, WeierstrassCurve.Affine.Point.some.injEq] at hv
          obtain ⟨hx, hy⟩ := hv
          have hs : s1 = s2 := Subtype.ext hx
          subst hs
          have hYne : shortY0 a b s1.1 ≠ 0 :=
            shortY0_ne_zero_preΨ_ell h2 hell5 hellprime hΔ
              (short_preΨ_ell_eval_eq_zero_of_mem_roots hell0 s1.2)
          have hbf : bf1 = bf2 := by
            cases bf1 <;> cases bf2
            · rfl
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination -hy)).resolve_left h2)
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination hy)).resolve_left h2)
            · rfl
          rw [hbf]
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨none, Subtype.ext rfl⟩
      | some h =>
        rename_i x y
        have heq : y ^ 2 = x ^ 3 + a * x + b := by
          have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simpa [shortCurve] using h1
        have h2y : (2 : K) * y ≠ 0 := by
          intro hz
          have hy0 : y = 0 := (mul_eq_zero.mp hz).resolve_left h2
          have hneg : WeierstrassCurve.Affine.Point.some h
              = -WeierstrassCurve.Affine.Point.some h := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp only [WeierstrassCurve.Affine.Point.some.injEq,
              WeierstrassCurve.Affine.negY]
            refine ⟨trivial, ?_⟩
            simp [shortCurve, hy0]
          have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
            rw [two_nsmul]
            nth_rewrite 1 [hneg]
            simp
          have hellP : (ell : ℕ) • WeierstrassCurve.Affine.Point.some h =
              WeierstrassCurve.Affine.Point.some h := by
            rw [ht, add_nsmul, mul_nsmul, h2P, smul_zero, zero_add, one_nsmul]
          rw [hellP] at hP
          exact WeierstrassCurve.Affine.Point.some_ne_zero h hP
        have hPz : (ell : ℤ) • shortP a b x y h = 0 := by exact_mod_cast hP
        have hψ : ((shortCurve a b).ψ (ell : ℤ)).evalEval x y = 0 :=
          (ψ_eq_zero_iff_zsmul_eq_zero a b h h2y).mpr hPz
        rw [short_ψ_evalEval a b heq, if_neg (odd_cast_ne_even hell5 hellprime)] at hψ
        simp only [mul_one] at hψ
        have hmem : x ∈ ((shortCurve a b).preΨ (ell : ℤ)).roots.toFinset := by
          rw [Multiset.mem_toFinset,
            Polynomial.mem_roots ((shortCurve a b).preΨ_ne_zero hell0)]
          exact hψ
        have hsq : (shortY0 a b x) ^ 2 = y ^ 2 := by rw [shortY0_sq, heq]
        rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hY | hY
        · refine ⟨some ⟨⟨x, hmem⟩, true⟩, ?_⟩
          apply Subtype.ext
          simp only [ellTorsionRev, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
        · refine ⟨some ⟨⟨x, hmem⟩, false⟩, ?_⟩
          apply Subtype.ext
          simp only [ellTorsionRev, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
  rw [Nat.card_congr (Equiv.ofBijective (ellTorsionRev h2 hell5 hellprime hell0 hΔ) hbij).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_bool, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, short_preΨ_ell_roots_card h2 hell5 hellprime hell0 hΔ]
  rw [ht]
  have e1 : (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by ring
  have e2 : (((2 * t + 1) ^ 2 - 1) / 2) = 2 * t ^ 2 + 2 * t := by
    rw [e1]
    omega
  rw [e2, e1]
  ring

end AlgClosedCard

theorem card_ell_torsion [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hell5 : 5 ≤ ell) (hellprime : ell.Prime) (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card {P : W.toAffine.Point // (ell : ℕ) • P = 0} = ell ^ 2 := by
  classical
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Invertible (3 : K) := invertibleOfNonzero h3
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_isShortNF W
  haveI : (C • W).IsShortNF := hC
  have hEq : C • W = shortCurve (C • W).a₄ (C • W).a₆ := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨WeierstrassCurve.IsShortNF.a₁, WeierstrassCurve.IsShortNF.a₂,
      WeierstrassCurve.IsShortNF.a₃, rfl, rfl⟩
  have hΔ : (shortCurve (C • W).a₄ (C • W).a₆).Δ ≠ 0 := by
    rw [← hEq]
    exact (inferInstance : (C • W).IsElliptic).isUnit.ne_zero
  have e := variableChangePointAddEquiv W C
  have e2 : {P : (C • W).toAffine.Point // (ell : ℕ) • P = 0}
      ≃ {P : W.toAffine.Point // (ell : ℕ) • P = 0} :=
    { toFun := fun ⟨P, hP⟩ => ⟨e P, by rw [← map_nsmul, hP, map_zero]⟩
      invFun := fun ⟨P, hP⟩ => ⟨e.symm P, by
        apply e.injective
        rw [map_nsmul, AddEquiv.apply_symm_apply, hP, map_zero]⟩
      left_inv := fun ⟨P, hP⟩ => by simp
      right_inv := fun ⟨P, hP⟩ => by simp }
  rw [← Nat.card_congr e2, hEq]
  exact card_ell_torsion_short h2 hell5 hellprime hell0 hΔ

theorem card_ell_torsion_baseChange (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hell5 : 5 ≤ ell) (hellprime : ell.Prime)
    (hpell : p ≠ ell)
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic] :
    Nat.card {P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point // (ell : ℕ) • P = 0} = ell ^ 2 := by
  have hdvd2 : ¬ p ∣ 2 := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have hdvd3 : ¬ p ∣ 3 := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have hdvdell : ¬ p ∣ ell := fun hd =>
    hpell ((Nat.prime_dvd_prime_iff_eq Fact.out hellprime).mp hd)
  have h2K : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 2 hdvd2
    exact_mod_cast h
  have h3K : (3 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 3 hdvd3
    exact_mod_cast h
  have hell0K : (((ell : ℤ)) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p ell hdvdell
    exact_mod_cast h
  haveI : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).IsElliptic :=
    ⟨(inferInstance : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic).isUnit⟩
  exact card_ell_torsion h2K h3K hell5 hellprime hell0K _

end CardEll

section Transfer

variable {K : Type*} [Field K] {a b x0 y0 : K} {d : ℕ}

/-- Periodicity of division-polynomial values at a point of exact order `d`:
    `ψ_{r+jd} = ψ_r · λ^{j(j-1)/2} · (ψ_{r+d}/ψ_r)^j` with
    `λ = -ψ_{d+1}ψ_{d-1}`, by two-step induction using Ward's identity
    `W_{m+d}W_{m-d} = λW_m²` at the point. -/
lemma psi_periodic (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd3 : 3 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    {r : ℤ} (hr : ((shortCurve a b).ψ r).evalEval x0 y0 ≠ 0) :
    ∀ j : ℕ, ((shortCurve a b).ψ (r + (j : ℤ) * (d : ℤ))).evalEval x0 y0 =
      ((shortCurve a b).ψ r).evalEval x0 y0 *
        (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (j * (j - 1) / 2) *
        (((shortCurve a b).ψ (r + (d : ℤ))).evalEval x0 y0 /
          ((shortCurve a b).ψ r).evalEval x0 y0) ^ j := by
  have hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) →
      ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0 := by
    intro j hj hψ0
    apply hj
    have hjP : j • shortP a b x0 y0 hns = 0 :=
      (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψ0
    have hz : (j.natAbs) • shortP a b x0 y0 hns = 0 := by
      rcases le_total (0 : ℤ) j with hj0 | hj0
      · have e : (((j.natAbs : ℕ)) : ℤ) = j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e]; exact hjP
        exact_mod_cast h2
      · have e : (((j.natAbs : ℕ)) : ℤ) = -j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e, neg_zsmul, hjP, neg_zero]
        exact_mod_cast h2
    have hdvd : d ∣ j.natAbs := by
      rw [← hord]
      exact addOrderOf_dvd_of_nsmul_eq_zero hz
    have hdvdZ : ((d : ℤ)) ∣ ((j.natAbs : ℤ)) := by exact_mod_cast hdvd
    rw [Int.natCast_natAbs] at hdvdZ
    rcases abs_choice j with h' | h' <;> rw [h'] at hdvdZ
    · exact hdvdZ
    · exact dvd_neg.mp hdvdZ
  have hψd : ((shortCurve a b).ψ (d : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  have hψp1 : ((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have hdvd : d ∣ d + 1 := by exact_mod_cast h
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : c ≤ 1 := by
      by_contra hc2
      push_neg at hc2
      have hge : d * 2 ≤ d * c := Nat.mul_le_mul_left d hc2
      omega
    interval_cases c <;> omega
  have hψm1 : ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have h3 : d ∣ d - 1 := by
      have h2 : (((d - 1 : ℕ)) : ℤ) = (d : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      rw [← h2] at h
      exact_mod_cast h
    have hle : d ≤ d - 1 := Nat.le_of_dvd (by omega) h3
    omega
  have hψrd : ((shortCurve a b).ψ (r + (d : ℤ))).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have hnr : ((d : ℤ) ∣ r) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨c - 1, by linear_combination hc⟩
    exact hr (by
      apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
      obtain ⟨c, hc⟩ := hnr
      have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
        rw [← hord]; exact addOrderOf_nsmul_eq_zero _
      have h2 : (d : ℤ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast h1
      rw [hc, mul_comm ((d : ℤ)) c, mul_zsmul, h2, smul_zero])
  have hlam : (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
      ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hψp1) hψm1
  have hWard : ∀ m : ℤ,
      ((shortCurve a b).ψ (m + (d : ℤ))).evalEval x0 y0 *
          ((shortCurve a b).ψ (m - (d : ℤ))).evalEval x0 y0 =
        (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
          (((shortCurve a b).ψ m).evalEval x0 y0) ^ 2 := by
    intro m
    have h := Imscribing.Millennium.BSDYWStep.shortψ_eds a b (x := x0) (y := y0) m (d : ℤ)
    rw [hψd] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_sub] at h
    linear_combination h
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · simp
      · have he0 : ((1 : ℕ) * (1 - 1) / 2) = 0 := rfl
        simp only [Nat.cast_one, one_mul, he0, pow_zero, pow_one, mul_one]
        rw [← mul_div_assoc]
        exact (mul_div_cancel_left₀ _ hr).symm
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      have hne0 : ((shortCurve a b).ψ (r + (j : ℤ) * (d : ℤ))).evalEval x0 y0 ≠ 0 := by
        rw [ih0]
        exact mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ hlam))
          (pow_ne_zero _ (div_ne_zero hψrd hr))
      have hW := hWard (r + ((j : ℤ) + 1) * (d : ℤ))
      have eidx2 : r + ((j : ℤ) + 1) * (d : ℤ) + (d : ℤ) =
          r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ) := by push_cast; ring
      have eidx0 : r + ((j : ℤ) + 1) * (d : ℤ) - (d : ℤ) = r + (j : ℤ) * (d : ℤ) := by ring
      rw [eidx2, eidx0] at hW
      have hcast1 : (((j + 1 : ℕ)) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
      rw [hcast1] at ih1
      rw [ih0, ih1] at hW
      have hpow : (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
            (((j + 2) * ((j + 2) - 1) / 2)) *
          (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (j * (j - 1) / 2) =
          (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
            ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
              ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
              ((j + 1) * ((j + 1) - 1) / 2)) ^ 2 := by
        have hexp : (j + 2) * ((j + 2) - 1) / 2 + j * (j - 1) / 2 =
            1 + 2 * ((j + 1) * ((j + 1) - 1) / 2) := by
          rw [← Nat.choose_two_right, ← Nat.choose_two_right, ← Nat.choose_two_right,
            Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
          have h1 : (j + 1).choose 2 = j + j.choose 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
          change j.choose 0 + j + (j + 1).choose 2 + j.choose 2 = 1 + 2 * (j + 1).choose 2
          rw [h1]
          simp only [Nat.choose_zero_right]
          ring
        calc (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
              ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
              (((j + 2) * ((j + 2) - 1) / 2)) *
            (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
              ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (j * (j - 1) / 2)
            = (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
                ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
                (((j + 2) * ((j + 2) - 1) / 2) + (j * (j - 1) / 2)) := (pow_add _ _ _).symm
          _ = (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
                ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
                (1 + 2 * ((j + 1) * ((j + 1) - 1) / 2)) := by rw [hexp]
          _ = (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
                ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
                ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
                  ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^
                  ((j + 1) * ((j + 1) - 1) / 2)) ^ 2 := by
              rw [pow_add, pow_one, pow_mul']
      apply mul_right_cancel₀ (b := ((shortCurve a b).ψ r).evalEval x0 y0 *
        (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (j * (j - 1) / 2) *
        (((shortCurve a b).ψ (r + (d : ℤ))).evalEval x0 y0 /
          ((shortCurve a b).ψ r).evalEval x0 y0) ^ j)
      · exact mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ hlam))
          (pow_ne_zero _ (div_ne_zero hψrd hr))
      · rw [hW]
        linear_combination
          -(((shortCurve a b).ψ r).evalEval x0 y0) ^ 2 *
            ((((shortCurve a b).ψ (r + (d : ℤ))).evalEval x0 y0 /
              ((shortCurve a b).ψ r).evalEval x0 y0)) ^ (2 * j + 2) * hpow

/-- At a point of exact order `d`, for `n = kd`: `ψ_{2n-2} = -2y₀ψ_{n-1}⁴`. -/
lemma psi_two_mul_sub_two (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd3 : 3 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hdvd : d ∣ n) :
    ((shortCurve a b).ψ (2 * (n : ℤ) - 2)).evalEval x0 y0 =
      -2 * y0 * (((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x0 y0) ^ 4 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    by_contra hc
    push_neg at hc
    interval_cases k
    simp at hk
    omega
  have hψd : ((shortCurve a b).ψ (d : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  have hψm1 : ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have h3 : d ∣ d - 1 := by
      have h2 : (((d - 1 : ℕ)) : ℤ) = (d : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      rw [← h2] at h
      exact_mod_cast h
    have hle : d ≤ d - 1 := Nat.le_of_dvd (by omega) h3
    omega
  have hψp1 : ((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have hdvd' : d ∣ d + 1 := by exact_mod_cast h
    obtain ⟨c, hc⟩ := hdvd'
    have hc0 : c ≤ 1 := by
      by_contra hc2
      push_neg at hc2
      have hge : d * 2 ≤ d * c := Nat.mul_le_mul_left d hc2
      omega
    interval_cases c <;> omega
  have hψm2 : ((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro h
    have h3 : d ∣ d - 2 := by
      have h2 : (((d - 2 : ℕ)) : ℤ) = (d : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ d)]
        norm_num
      rw [← h2] at h
      exact_mod_cast h
    have hle : d ≤ d - 2 := Nat.le_of_dvd (by omega) h3
    omega
  have hψm2' : ((shortCurve a b).ψ (((d - 2 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    have e : (((d - 2 : ℕ)) : ℤ) = (d : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]
      norm_num
    rw [e]
    exact hψm2
  have hψneg1 : ((shortCurve a b).ψ (-1)).evalEval x0 y0 = -1 := by
    simp [show (-1 : ℤ) = -(1 : ℤ) from rfl, WeierstrassCurve.ψ_neg]
  have hψneg2 : ((shortCurve a b).ψ (-2)).evalEval x0 y0 = -2 * y0 := by
    have h1 : ((shortCurve a b).ψ (-2)).evalEval x0 y0 =
        -(((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0) := by
      simp [WeierstrassCurve.ψ_neg]
    rw [h1, shortCurve_ψ₂_evalEval, neg_mul]
  have hlamne : (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
      ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hψp1) hψm1
  -- bracket identity from the `k = 1` case via BSDState at `d - 1`
  have hbrack : (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
        ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 *
        (((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) ^ 2 =
      (2 * y0) ^ 2 * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4 := by
    have hper := psi_periodic heq h2y hd3 hdodd hns hord (r := -2)
      (by rw [hψneg2, neg_mul]; exact neg_ne_zero.mpr h2y) 2
    have eidx : (-2 : ℤ) + ((2 : ℕ) : ℤ) * (d : ℤ) = 2 * (d : ℤ) - 2 := by push_cast; ring
    have eidx2 : (-2 : ℤ) + (d : ℤ) = (d : ℤ) - 2 := by ring
    rw [eidx] at hper
    rw [eidx2, hψneg2] at hper
    have hbsd : ((shortCurve a b).ψ (2 * (d : ℤ) - 2)).evalEval x0 y0 =
        -2 * y0 * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4 := by
      have hψb : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 →
          ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0 := by
        intro k hk1 hkell'
        apply hψne
        intro hd
        have hd' : d ∣ k := by exact_mod_cast hd
        have hle : d ≤ k := Nat.le_of_dvd (by omega) hd'
        omega
      obtain ⟨xn, yn, hn, hPeqn, -, hyn⟩ :=
        BSDState_bounded a b hns h2y (by omega : 1 ≤ d - 1) hψb
      have hneg : (((d - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns = -shortP a b x0 y0 hns := by
        have hsum : (((d - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns = 0 := by
          have e : (((d - 1 : ℕ)) : ℤ) + 1 = (d : ℤ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]
            norm_num
          calc (((d - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns + shortP a b x0 y0 hns
              = ((((d - 1 : ℕ)) : ℤ) + 1) • shortP a b x0 y0 hns := by
                rw [add_zsmul, one_zsmul]
            _ = 0 := by
                rw [e]
                exact (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψd
        exact eq_neg_of_add_eq_zero_left hsum
      have hyn_eq : yn = -y0 := by
        have h1 : yCoord a b ((((d - 1 : ℕ)) : ℤ) • shortP a b x0 y0 hns) = yn := by
          rw [hPeqn]
          rfl
        rw [hneg] at h1
        have h2 : yCoord a b (-shortP a b x0 y0 hns) = -y0 := by
          show yCoord a b (-WeierstrassCurve.Affine.Point.some hns) = -y0
          rw [WeierstrassCurve.Affine.Point.neg_some]
          show (shortCurve a b).toAffine.negY x0 y0 = -y0
          simp [shortCurve, WeierstrassCurve.Affine.negY]
        rw [h2] at h1
        exact h1.symm
      have hcast : (((d - 1 : ℕ)) : ℤ) = (d : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        norm_num
      rw [hcast] at hyn
      have hyW : yn = ((shortCurve a b).ψ (2 * ((d : ℤ) - 1))).evalEval x0 y0 /
          (2 * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4) := hyn
      rw [hyn_eq] at hyW
      have hψdm1 : ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 := hψm1
      have h2ne : (2 : K) * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4 ≠ 0 :=
        mul_ne_zero (mul_ne_zero_iff.mp h2y).1 (pow_ne_zero 4 hψdm1)
      rw [eq_div_iff h2ne] at hyW
      have e2 : 2 * ((d : ℤ) - 1) = 2 * (d : ℤ) - 2 := by ring
      rw [e2] at hyW
      linear_combination -hyW
    have hexp1 : ((2 : ℕ) * (2 - 1) / 2) = 1 := rfl
    rw [hexp1] at hper
    have hper2 : (-2 * y0) * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4 =
        -2 * y0 * ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
          (((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) ^ 2 / (2 * y0) ^ 2 := by
      calc (-2 * y0) * (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4
          = ((shortCurve a b).ψ (2 * (d : ℤ) - 2)).evalEval x0 y0 := by
            rw [hbsd]
        _ = -2 * y0 * ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
              ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
              (((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) ^ 2 / (2 * y0) ^ 2 := by
            rw [hper, div_pow, show ((-2 * y0) ^ 2) = (2 * y0) ^ 2 from by ring, pow_one,
              ← mul_div_assoc]
    have hper3 : (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4 =
        ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) *
          (((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) ^ 2 / (2 * y0) ^ 2 := by
      apply mul_left_cancel₀ (a := (-2 * y0))
        (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero_iff.mp h2y).1) (mul_ne_zero_iff.mp h2y).2)
      linear_combination hper2
    rw [mul_comm ((2 * y0) ^ 2) ((((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4),
      ← div_eq_iff (pow_ne_zero 2 h2y)]
    exact hper3.symm
  -- general case via periodicity at `r = -2` and `r = -1`
  have hper2 := psi_periodic heq h2y hd3 hdodd hns hord (r := -2)
    (by rw [hψneg2, neg_mul]; exact neg_ne_zero.mpr h2y) (2 * k)
  have hper1 := psi_periodic heq h2y hd3 hdodd hns hord (r := -1)
    (by rw [hψneg1]; norm_num) k
  have eidx2k : (-2 : ℤ) + (((2 * k : ℕ)) : ℤ) * (d : ℤ) = 2 * (n : ℤ) - 2 := by
    rw [hk]
    push_cast
    ring
  have eidxk : (-1 : ℤ) + ((k : ℤ)) * (d : ℤ) = (n : ℤ) - 1 := by
    rw [hk]
    push_cast
    ring
  rw [eidx2k] at hper2
  rw [eidxk] at hper1
  have e2d : (-2 : ℤ) + (d : ℤ) = (d : ℤ) - 2 := by ring
  have e1d : (-1 : ℤ) + (d : ℤ) = (d : ℤ) - 1 := by ring
  rw [e2d, hψneg2] at hper2
  rw [e1d, hψneg1] at hper1
  have hbr2 : ((((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) / (-2 * y0)) ^ 2 =
      ((((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ 4) /
        ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2
      (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero_iff.mp h2y).1) (mul_ne_zero_iff.mp h2y).2)),
      div_mul_eq_mul_div, eq_div_iff hlamne]
    linear_combination hbrack
  have hev : Even (k * (k - 1)) := by
    have h := Nat.even_mul_succ_self (k - 1)
    rw [Nat.sub_add_cancel hk1] at h
    obtain ⟨s, hs⟩ := h
    exact ⟨s, by rw [mul_comm]; exact hs⟩
  have hψnm1 : (((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x0 y0) ^ 4 =
      ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
          ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (2 * k * (k - 1)) *
        (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (4 * k) := by
    rw [hper1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, div_pow]
    have hneg1 : ((-1 : K)) ^ (k * 4) = 1 := by
      rw [pow_mul']
      norm_num
    obtain ⟨s, hs⟩ := hev
    have hexp' : k * (k - 1) / 2 * 4 = 2 * k * (k - 1) := by
      have h2x : 2 * k * (k - 1) = 2 * (k * (k - 1)) := by ring
      omega
    rw [hneg1, hexp', show k * 4 = 4 * k from by ring]
    norm_num
  have hexp2 : (2 * k) * ((2 * k) - 1) / 2 = 2 * k * (k - 1) + k := by
    have h1 : (2 * k) * ((2 * k) - 1) = 2 * (2 * k * (k - 1) + k) := by
      cases k with
      | zero => simp at hk1
      | succ k =>
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub]
        simp only [Nat.add_sub_cancel]
        ring
    omega
  calc ((shortCurve a b).ψ (2 * (n : ℤ) - 2)).evalEval x0 y0
      = (-2 * y0) *
          ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (2 * k * (k - 1) + k) *
          ((((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) / (-2 * y0)) ^ (2 * k) := by
        rw [hper2, hexp2]
    _ = (-2 * y0) *
          ((-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (2 * k * (k - 1)) *
          (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) ^ (4 * k) := by
        rw [pow_add, pow_mul ((((shortCurve a b).ψ ((d : ℤ) - 2)).evalEval x0 y0) / (-2 * y0)) 2 k,
          hbr2, div_pow, ← pow_mul (((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0) 4 k]
        have hlk : (-((shortCurve a b).ψ ((d : ℤ) + 1)).evalEval x0 y0) *
            ((shortCurve a b).ψ ((d : ℤ) - 1)).evalEval x0 y0 ≠ 0 := hlamne
        field_simp [pow_ne_zero k hlk]
    _ = -2 * y0 * (((shortCurve a b).ψ ((n : ℤ) - 1)).evalEval x0 y0) ^ 4 := by
        rw [mul_assoc, ← hψnm1]

lemma snd_Bk_sub_one (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    {n : ℕ} (hnodd : Odd n) (hn3 : 3 ≤ n)
    (hψm1ne : ((shortCurve a b).ψ (((n - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0)
    (hx0 : ((shortCurve a b).preΨ (n : ℤ)).eval x0 = 0) :
    (Bk a b x0 y0 (n - 1)).snd =
      1 - ((shortCurve a b).preΨ (n : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((n - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ)).eval x0)⁻¹ := by
  have hΨSqne : (aeval (xS x0) ((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ))).fst ≠ 0 := by
    rw [aeval_xS_fst]
    have heq' : (shortCurve a b).toAffine.Equation x0 y0 := by
      rw [Affine.equation_iff]
      simp [shortCurve, heq]
    rw [← ψ_sq_evalEval_eq_ΨSq_eval heq']
    exact pow_ne_zero 2 hψm1ne
  have hinvΨSq : aeval (xS x0) ((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ)) *
      (aeval (xS x0) ((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ)))⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel hΨSqne
  have hBk_eq : Bk a b x0 y0 (n - 1) =
      xS x0 - preS a b x0 (n : ℤ) * preS a b x0 (((n - 2 : ℕ)) : ℤ) *
        (aeval (xS x0) ((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ)))⁻¹ := by
    have hj1 : (((n - 1 : ℕ)) : ℤ) + 1 = (n : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have hj2 : (((n - 1 : ℕ)) : ℤ) - 1 = (((n - 2 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
      ring
    have hEven : Even (((n - 1 : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      obtain ⟨t, ht⟩ : ∃ t, n = 2 * t + 1 := hnodd
      have : n = 2 * t + 1 := ht
      rw [this]
      push_cast
      refine ⟨(t : ℤ), by ring⟩
    unfold Bk
    rw [ΦS_eq, hj1, hj2, if_pos hEven]
    linear_combination (xS x0) * hinvΨSq
  have hsndBk : (Bk a b x0 y0 (n - 1)).snd =
      1 - ((shortCurve a b).preΨ (n : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((n - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((n - 1 : ℕ)) : ℤ)).eval x0)⁻¹ := by
    rw [hBk_eq]
    have hfste : (preS a b x0 (n : ℤ)).fst = 0 := by
      rw [preS, aeval_xS_fst]
      exact hx0
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inv, xS_snd, hfste, mul_zero, zero_mul, add_zero, zero_add,
      smul_eq_mul, op_smul_eq_smul]
    rw [preS, preS, aeval_xS_snd, aeval_xS_fst, aeval_xS_fst]
    ring
  exact hsndBk

lemma WS_sq_eq_zero_of_fst_eq_zero {z : K[ε]} (hz : z.fst = 0) : z ^ 2 = 0 := by
  have h1 : z = inr z.snd := by
    rw [← inl_fst_add_inr_snd_eq z, hz]
    simp
  rw [h1, pow_two]
  exact inr_mul_inr _ _ _

lemma inv_pow_dn (z : K[ε]) (n : ℕ) : (z ^ n)⁻¹ = (z⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', TrivSqZeroExt.mul_inv_rev, ih, pow_succ']
    exact mul_comm _ _

set_option maxHeartbeats 1600000 in
/-- Periodicity in `K[ε]`:  `WS_{r+jd} = WS_r · Λ^{j(j-1)/2} · (WS_{r+d}/WS_r)^j`
    with `Λ = -WS_{d+1}WS_{d-1}`, for `WS_r` a unit. -/
lemma WS_periodic (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd3 : 3 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    {r : ℤ} (hr : (WS a b x0 y0 r).fst ≠ 0) :
    ∀ j : ℕ, WS a b x0 y0 (r + (j : ℤ) * (d : ℤ)) =
      WS a b x0 y0 r *
        (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
        (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j := by
  have hψd : ((shortCurve a b).ψ (d : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  have hWSd2 : (WS a b x0 y0 (d : ℤ)) ^ 2 = 0 :=
    WS_sq_eq_zero_of_fst_eq_zero (by rw [WS_fst]; exact hψd)
  have hWard : ∀ m : ℤ,
      WS a b x0 y0 (m + (d : ℤ)) * WS a b x0 y0 (m - (d : ℤ)) =
        (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) *
          (WS a b x0 y0 m) ^ 2 := by
    intro m
    have h := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) m (d : ℤ)
    have h2 : (WS a b x0 y0 (d : ℤ)) ^ 2 = 0 := hWSd2
    rw [h2] at h
    simp only [mul_zero, zero_mul, sub_zero] at h
    linear_combination h
  have hunit : ∀ j : ℕ, (WS a b x0 y0 (r + (j : ℤ) * (d : ℤ))).fst ≠ 0 := by
    intro j
    rw [WS_fst]
    apply hψne
    intro hd
    have hnr : ¬((d : ℤ) ∣ r) := by
      intro hrr
      apply hr
      rw [WS_fst]
      apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
      obtain ⟨c, hc⟩ := hrr
      have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
        rw [← hord]; exact addOrderOf_nsmul_eq_zero _
      have h2 : (d : ℤ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast h1
      rw [hc, mul_comm ((d : ℤ)) c, mul_zsmul, h2, smul_zero]
    obtain ⟨c, hc⟩ := hd
    exact hnr ⟨c - (j : ℤ), by linear_combination hc⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · simp
      · have he0 : ((1 : ℕ) * (1 - 1) / 2) = 0 := rfl
        simp only [Nat.cast_one, one_mul, he0, pow_zero, pow_one, mul_one]
        linear_combination -(WS a b x0 y0 (r + (d : ℤ))) *
          (TrivSqZeroExt.mul_inv_cancel hr : WS a b x0 y0 r * (WS a b x0 y0 r)⁻¹ = 1)
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      have hW := hWard (r + ((j : ℤ) + 1) * (d : ℤ))
      have eidx2 : r + ((j : ℤ) + 1) * (d : ℤ) + (d : ℤ) =
          r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ) := by push_cast; ring
      have eidx0 : r + ((j : ℤ) + 1) * (d : ℤ) - (d : ℤ) = r + (j : ℤ) * (d : ℤ) := by ring
      rw [eidx2, eidx0] at hW
      have hcast1 : (((j + 1 : ℕ)) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
      rw [hcast1] at ih1
      rw [ih0, ih1] at hW
      have hpow : (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
            (((j + 2) * ((j + 2) - 1) / 2)) *
          (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) =
          (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) *
            ((-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
              ((j + 1) * ((j + 1) - 1) / 2)) ^ 2 := by
        have hexp : (j + 2) * ((j + 2) - 1) / 2 + j * (j - 1) / 2 =
            1 + 2 * ((j + 1) * ((j + 1) - 1) / 2) := by
          rw [← Nat.choose_two_right, ← Nat.choose_two_right, ← Nat.choose_two_right,
            Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
          have h1 : (j + 1).choose 2 = j + j.choose 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
          change j.choose 0 + j + (j + 1).choose 2 + j.choose 2 = 1 + 2 * (j + 1).choose 2
          rw [h1]
          simp only [Nat.choose_zero_right]
          ring
        calc (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
              (((j + 2) * ((j + 2) - 1) / 2)) *
            (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2)
            = (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                (((j + 2) * ((j + 2) - 1) / 2) + (j * (j - 1) / 2)) := (pow_add _ _ _).symm
          _ = (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                (1 + 2 * ((j + 1) * ((j + 1) - 1) / 2)) := by rw [hexp]
          _ = (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) *
                ((-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                  ((j + 1) * ((j + 1) - 1) / 2)) ^ 2 := by
              rw [pow_add, pow_one, pow_mul']
      -- cancel the unit `WS_{r+jd}` on the right
      have hinv0 : (WS a b x0 y0 (r + (j : ℤ) * (d : ℤ))) *
          (WS a b x0 y0 (r + (j : ℤ) * (d : ℤ)))⁻¹ = 1 :=
        TrivSqZeroExt.mul_inv_cancel (hunit j)
      have hgoal : WS a b x0 y0 (r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ)) *
            (WS a b x0 y0 r *
              (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
              (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j) =
          (WS a b x0 y0 r *
            (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
              (((j + 2) * ((j + 2) - 1) / 2)) *
            (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ (j + 2)) *
            (WS a b x0 y0 r *
              (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
              (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j) := by
        have hW2 : WS a b x0 y0 (r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ)) *
              (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j) =
            (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) *
              (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                  ((j + 1) * ((j + 1) - 1) / 2) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ (j + 1)) ^ 2 := by
          exact hW
        rw [hW2]
        linear_combination
          -((WS a b x0 y0 r) ^ 2 *
            ((WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ (2 * j + 2))) * hpow
      calc WS a b x0 y0 (r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ))
          = (WS a b x0 y0 (r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ)) *
              (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j)) *
              (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j)⁻¹ := by
            rw [← ih0]
            linear_combination
              -(WS a b x0 y0 (r + (((j + 2 : ℕ)) : ℤ) * (d : ℤ))) * hinv0
        _ = WS a b x0 y0 r *
              (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                (((j + 2) * ((j + 2) - 1) / 2)) *
              (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ (j + 2) := by
            rw [hgoal]
            have hne : (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j) *
                (WS a b x0 y0 r *
                  (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^ (j * (j - 1) / 2) *
                  (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ j)⁻¹ = 1 := by
              rw [← ih0]
              exact hinv0
            linear_combination
              (WS a b x0 y0 r *
                (-WS a b x0 y0 ((d : ℤ) + 1) * WS a b x0 y0 ((d : ℤ) - 1)) ^
                  (((j + 2) * ((j + 2) - 1) / 2)) *
                (WS a b x0 y0 (r + (d : ℤ)) * (WS a b x0 y0 r)⁻¹) ^ (j + 2)) * hne

lemma Bk_eq_zero_of_dvd (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    {k : ℕ} (hk0 : 0 < k) (hdvd : d ∣ k) :
    Bk a b x0 y0 k = 0 := by
  have hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    obtain ⟨c, hc⟩ := hdvd
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    have h2 : (d : ℤ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast h1
    have e : (((k : ℕ)) : ℤ) = (d : ℤ) * (c : ℤ) := by
      rw [hc]
      push_cast
      ring
    rw [e, mul_comm ((d : ℤ)) (c : ℤ), mul_zsmul, h2, smul_zero]
  have hWSk2 : (WS a b x0 y0 (k : ℤ)) ^ 2 = 0 :=
    WS_sq_eq_zero_of_fst_eq_zero (by rw [WS_fst]; exact hψk)
  have hΨSq0 : aeval (xS x0) ((shortCurve a b).ΨSq (k : ℤ)) = 0 := by
    rw [preS_sq_ΨSqS heq h2y]
    exact hWSk2
  unfold Bk
  rw [hΨSq0]
  simp

lemma Zk_eq_zero_of_dvd (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    {k : ℕ} (hk0 : 0 < k) (hdvd : d ∣ k) :
    Zk a b x0 y0 k = 0 := by
  have hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    obtain ⟨c, hc⟩ := hdvd
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    have h2 : (d : ℤ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast h1
    have e : (((k : ℕ)) : ℤ) = (d : ℤ) * (c : ℤ) := by
      rw [hc]
      push_cast
      ring
    rw [e, mul_comm ((d : ℤ)) (c : ℤ), mul_zsmul, h2, smul_zero]
  have hWSk2 : (WS a b x0 y0 (k : ℤ)) ^ 2 = 0 :=
    WS_sq_eq_zero_of_fst_eq_zero (by rw [WS_fst]; exact hψk)
  have hWSk4 : (WS a b x0 y0 (k : ℤ)) ^ 4 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hWSk2]
    simp
  simp [Zk, hWSk4]

lemma curve_two_BkZk (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    (Zk a b x0 y0 2) ^ 2 =
      (Bk a b x0 y0 2) ^ 3 + inl a * (Bk a b x0 y0 2) + inl b := by
  have h := (triple_two heq h2y).2.2.1
  rwa [tangent_y2 heq h2y, tangent_x2 heq h2y] at h

lemma inv_two_BkZk (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    (Bk a b x0 y0 2).snd * y0 = 2 * (Zk a b x0 y0 2).fst := by
  have h := tangent_inv heq h2y
  rw [tangent_y2 heq h2y, tangent_x2 heq h2y] at h
  exact_mod_cast h

lemma Bk_two_sub_fst_ne (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd5 : 5 ≤ d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) :
    (Bk a b x0 y0 2 - Bk a b x0 y0 (j * d - 1)).fst ≠ 0 := by
  have hdP : (d : ℤ) • shortP a b x0 y0 hns = 0 := by
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  have hψjd : ((shortCurve a b).ψ (((j * d : ℕ)) : ℤ)).evalEval x0 y0 = 0 := by
    apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
    have e : (((j * d : ℕ)) : ℤ) = (j : ℤ) * (d : ℤ) := by push_cast; ring
    rw [e, mul_zsmul, hdP, smul_zero]
  have hψ2ne : ((shortCurve a b).ψ ((2 : ℕ) : ℤ)).evalEval x0 y0 ≠ 0 := by
    have h2' : ((2 : ℕ) : ℤ) = 2 := by norm_num
    rw [h2', shortCurve_ψ₂_evalEval]
    exact h2y
  have hψ3ne : ((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have hd' : d ∣ 3 := by exact_mod_cast hd
    have hle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hd'
    omega
  have hψjdm1ne : ((shortCurve a b).ψ (((j * d - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have h1dvd : ((d : ℤ)) ∣ (((j * d : ℕ)) : ℤ) := by
      have e : (((j * d : ℕ)) : ℤ) = (d : ℤ) * (j : ℤ) := by push_cast; ring
      rw [e]
      exact dvd_mul_right _ _
    have h2 : ((d : ℤ)) ∣ (1 : ℤ) := by
      have e2 : (((j * d - 1 : ℕ)) : ℤ) = ((j * d : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub (Nat.mul_pos hj (by omega))]
        norm_num
      rw [e2] at hd
      have hsub := dvd_sub h1dvd hd
      simpa using hsub
    have h3 : IsUnit (d : ℤ) := isUnit_iff_dvd_one.mpr h2
    rw [Int.isUnit_iff] at h3
    omega
  have hf2 : (Bk a b x0 y0 2).fst =
      x0 - ((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0 *
        ((((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0) ^ 2)⁻¹ := by
    have h := Bk_fst heq h2y (k := 2) hψ2ne
    simp only [show ((2 : ℕ) : ℤ) = 2 from rfl, show ((2 : ℤ) + 1) = 3 from rfl,
      show ((2 : ℤ) - 1) = 1 from rfl] at h
    have hψ1val : ((shortCurve a b).ψ (1 : ℤ)).evalEval x0 y0 = 1 := by simp
    rw [h, hψ1val, mul_one]
  have hfj : (Bk a b x0 y0 (j * d - 1)).fst = x0 := by
    have h := Bk_fst heq h2y (k := j * d - 1) hψjdm1ne
    have e1 : (((j * d - 1 : ℕ)) : ℤ) + 1 = (((j * d : ℕ)) : ℤ) := by
      rw [Nat.cast_sub (Nat.mul_pos hj (by omega))]
      norm_num
    rw [h, e1, hψjd]
    simp
  rw [TrivSqZeroExt.fst_sub, hf2, hfj]
  have hψ2val : ((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0 = 2 * y0 :=
    shortCurve_ψ₂_evalEval a b x0 y0
  rw [hψ2val, sub_sub_cancel_left]
  exact neg_ne_zero.mpr (mul_ne_zero hψ3ne (inv_ne_zero (pow_ne_zero 2 h2y)))

/-- ★★ bridge identity, proved by three Ward identities with cancellation.
    With `p=WS_{2m-2}`, `u=WS_4`, `A1=WS_{m-1}`, `q=WS_{2m}`, `t=WS_2`,
    `Dm3=WS_{m-3}`, `r=WS_{2m-4}`, `C=WS_{m+1}`:
      `p·u·A1² = (q·t)·Dm3² + (r·t)·C²`.
    The three Ward instances are at `(m+1,m-3)`, `(m+1,m-1)`, `(m-1,m-3)`. -/
lemma star_star_int (m : ℤ) :
    WS a b x0 y0 (2 * m - 2) * WS a b x0 y0 4 * (WS a b x0 y0 (m - 1)) ^ 2 =
      (WS a b x0 y0 (2 * m) * WS a b x0 y0 2) * (WS a b x0 y0 (m - 3)) ^ 2 +
        (WS a b x0 y0 (2 * m - 4) * WS a b x0 y0 2) * (WS a b x0 y0 (m + 1)) ^ 2 := by
  have h1 := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) (m + 1) (m - 3)
  have h2 := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) (m + 1) (m - 1)
  have h3 := WS_ward (a := a) (b := b) (x0 := x0) (y0 := y0) (m - 1) (m - 3)
  have e1a : (m + 1) + (m - 3) = 2 * m - 2 := by ring
  have e1b : (m + 1) - (m - 3) = 4 := by ring
  have e1c : (m + 1) + 1 = m + 2 := by ring
  have e1d : (m + 1) - 1 = m := by ring
  have e1e : (m - 3) + 1 = m - 2 := by ring
  have e1f : (m - 3) - 1 = m - 4 := by ring
  rw [e1a, e1b, e1c, e1d, e1e, e1f] at h1
  have e2a : (m + 1) + (m - 1) = 2 * m := by ring
  have e2b : (m + 1) - (m - 1) = 2 := by ring
  have e2c : (m + 1) + 1 = m + 2 := by ring
  have e2d : (m + 1) - 1 = m := by ring
  have e2e : (m - 1) + 1 = m := by ring
  have e2f : (m - 1) - 1 = m - 2 := by ring
  rw [e2a, e2b, e2c, e2d, e2e, e2f] at h2
  have e3a : (m - 1) + (m - 3) = 2 * m - 4 := by ring
  have e3b : (m - 1) - (m - 3) = 2 := by ring
  have e3c : (m - 1) + 1 = m := by ring
  have e3d : (m - 1) - 1 = m - 2 := by ring
  have e3e : (m - 3) + 1 = m - 2 := by ring
  have e3f : (m - 3) - 1 = m - 4 := by ring
  rw [e3a, e3b, e3c, e3d, e3e, e3f] at h3
  linear_combination
    (WS a b x0 y0 (m - 1)) ^ 2 * h1 -
      (WS a b x0 y0 (m - 3)) ^ 2 * h2 -
        (WS a b x0 y0 (m + 1)) ^ 2 * h3

/-- `Zk.fst` is the Ward `y`-coordinate. -/
lemma Zk_fst_eq_yW (k : ℕ) :
    (Zk a b x0 y0 k).fst = yW (fun m => ((shortCurve a b).ψ m).evalEval x0 y0) (k : ℤ) := by
  unfold Zk yW
  simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, TrivSqZeroExt.fst_pow, WS_fst, two_fst_dn, div_eq_mul_inv, mul_assoc]

/-- `Bk.fst` is the Ward `x`-coordinate. -/
lemma Bk_fst_eq_xW (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) (k : ℕ)
    (hψ : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0) :
    (Bk a b x0 y0 k).fst = xW (x := x0) (fun m => ((shortCurve a b).ψ m).evalEval x0 y0) (k : ℤ) := by
  rw [Bk_fst heq h2y hψ]
  unfold xW
  simp [div_eq_mul_inv, mul_assoc]

/-- At a point of order dividing `m`, `yW(m-1) = -y0` via periodicity. -/
lemma yW_m_sub_one (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd3 : 3 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    {m : ℕ} (hm0 : 0 < m) (hdvd : d ∣ m) :
    yW (fun j => ((shortCurve a b).ψ j).evalEval x0 y0) ((m - 1 : ℕ) : ℤ) = -y0 := by
  have h := psi_two_mul_sub_two heq h2y hd3 hdodd hns hord hψne hm0 hdvd
  have h' : yW (fun j => ((shortCurve a b).ψ j).evalEval x0 y0) ((m - 1 : ℕ) : ℤ) =
      ((shortCurve a b).ψ (2 * (m : ℤ) - 2)).evalEval x0 y0 /
        (2 * (((shortCurve a b).ψ ((m : ℤ) - 1)).evalEval x0 y0) ^ 4) := by
    unfold yW
    have e1 : (2 * (((m - 1 : ℕ)) : ℤ)) = 2 * (m : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
    have e2 : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
    rw [e1, e2]
  rw [h'] at *
  have hψm1ne : ((shortCurve a b).ψ ((m : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have hd1 : ((d : ℤ)) ∣ (1 : ℤ) := by
      have hdm : ((d : ℤ)) ∣ (m : ℤ) := by exact_mod_cast hdvd
      have hsub := dvd_sub hdm hd
      simpa using hsub
    have hle : d ≤ 1 := by
      have h := Int.natAbs_dvd_natAbs.mpr hd1
      simpa using Nat.le_of_dvd (by norm_num) h
    omega
  rw [h]
  field_simp [h2y, hψm1ne]
  rw [mul_div_cancel_left₀ _ (show (2 : K) ≠ 0 from (mul_ne_zero_iff.mp h2y).1)]

/-- **Bridge fst identity `(a')` via the elliptic-curve group law.**
    At a point of exact order `d≥5` with `d | m`:
    `x((m+1)P) = lam₂² − x((m−1)P) − x(2P)` where `lam₂` is the slope from
    `(m−1)P = −P` to `2P`, proved by `(-P) + 2P = P` in the affine group law. -/
lemma bridge1_fst (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (hd5 : 5 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hdvd : d ∣ m)
    (hψm1 : ((shortCurve a b).ψ ((m : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((m : ℤ) + 1)).evalEval x0 y0 ≠ 0)
    (hψ2 : ((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0 ≠ 0)
    (hψ3 : ((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0 ≠ 0) :
    (Bk a b x0 y0 (m+1)).fst =
      (((Zk a b x0 y0 2).fst - (Zk a b x0 y0 (m-1)).fst) /
        ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 (m-1)).fst))^2 -
      (Bk a b x0 y0 (m-1)).fst - (Bk a b x0 y0 2).fst := by
  let P := shortP a b x0 y0 hns
  have h1z : (d : ℤ) • P = 0 := by
    have h1 : (d : ℕ) • P = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  have hmPz : (m : ℤ) • P = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    have e : (m : ℤ) = (d : ℤ) * (k : ℤ) := by rw [hk]; push_cast; ring
    rw [e, mul_comm, mul_zsmul, h1z, smul_zero]
  have hmP : (m : ℕ) • P = 0 := by exact_mod_cast hmPz
  have hψm : ((shortCurve a b).ψ (m : ℤ)).evalEval x0 y0 = 0 :=
    (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr hmPz
  have hxm1 : (Bk a b x0 y0 (m-1)).fst = x0 := by
    have hψk : ((shortCurve a b).ψ (((m - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
      have e : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
      rw [e]; exact hψm1
    rw [Bk_fst heq h2y hψk]
    have e : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
    rw [e]
    simp only [show (m : ℤ) - 1 + 1 = (m : ℤ) by ring]
    rw [hψm]; simp
  have hxmp1 : (Bk a b x0 y0 (m+1)).fst = x0 := by
    have hψk : ((shortCurve a b).ψ (((m + 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
      push_cast; exact hψp1
    rw [Bk_fst heq h2y hψk]
    push_cast
    simp only [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring]
    rw [hψm]; simp
  have hym1 : (Zk a b x0 y0 (m-1)).fst = -y0 := by
    rw [Zk_fst_eq_yW]
    exact yW_m_sub_one heq h2y (by omega : 3 ≤ d) hdodd hns hord hψne
      (by omega : 0 < m) hdvd
  have hx2ne : (Bk a b x0 y0 2).fst - x0 ≠ 0 := by
    have h2eq : (Bk a b x0 y0 2).fst =
        x0 - ((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0 /
          (((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0)^2 := by
      have h := Bk_fst heq h2y (k := 2) (by exact_mod_cast hψ2)
      rw [h]
      norm_num [div_eq_mul_inv]
    rw [h2eq]
    simp only [sub_sub_cancel_left]
    exact neg_ne_zero.mpr (div_ne_zero hψ3 (pow_ne_zero 2 hψ2))
  -- Coordinates of 2P via BSDState at n=2
  obtain ⟨xn2, yn2, hn2, h2P, hxn2, hyn2⟩ := BSDState_bounded a b hns h2y (n := 2) (by norm_num) (by
    intro j hj1 hj2
    interval_cases j
    · simp
    · exact_mod_cast hψ2)
  have hxn2' : xn2 = (Bk a b x0 y0 2).fst := by
    rw [hxn2, ← Bk_fst_eq_xW heq h2y 2 (by exact_mod_cast hψ2)]
  have hyn2' : yn2 = (Zk a b x0 y0 2).fst := by
    rw [hyn2, ← Zk_fst_eq_yW]
  have h2P' : (2 : ℕ) • P = WeierstrassCurve.Affine.Point.some hn2 := by
    have e : ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := rfl
    exact_mod_cast h2P
  -- -P
  have hneg : -P = WeierstrassCurve.Affine.Point.some ((WeierstrassCurve.Affine.nonsingular_neg (W' := (shortCurve a b).toAffine) x0 y0).mpr hns) := rfl
  have hnegY : (shortCurve a b).toAffine.negY x0 y0 = -y0 := by simp [shortCurve, WeierstrassCurve.Affine.negY]
  -- Group law: (-P) + 2P = P
  have hgroup : (-P) + ((2 : ℕ) • P) = P := by
    rw [two_nsmul, ← add_assoc, neg_add_cancel, zero_add]
  have hxy : ¬(x0 = xn2 ∧ (shortCurve a b).toAffine.negY x0 y0 = (shortCurve a b).toAffine.negY xn2 yn2) := by
    rintro ⟨hpair, -⟩
    apply hx2ne
    rw [← hxn2', hpair, sub_self]
  have hsum := WeierstrassCurve.Affine.Point.add_some (h₁ := ((WeierstrassCurve.Affine.nonsingular_neg (W' := (shortCurve a b).toAffine) x0 y0).mpr hns)) (h₂ := hn2) hxy
  -- hsum : some (neg...) + some hn2 = some (nonsingular_add ...)
  have hPeq : (WeierstrassCurve.Affine.Point.some ((WeierstrassCurve.Affine.nonsingular_neg (W' := (shortCurve a b).toAffine) x0 y0).mpr hns)) +
      (WeierstrassCurve.Affine.Point.some hn2) = P := by
    rw [← hneg, ← h2P']; exact hgroup
  rw [hsum] at hPeq
  have hxcoord : (shortCurve a b).toAffine.addX x0 xn2
      ((shortCurve a b).toAffine.slope x0 xn2 ((shortCurve a b).toAffine.negY x0 y0) yn2) = x0 := by
    have h := congrArg (fun Q => xCoord a b Q) hPeq
    simpa [xCoord_some] using h
  have hslope_eq : (shortCurve a b).toAffine.slope x0 (Bk a b x0 y0 2).fst
        ((shortCurve a b).toAffine.negY x0 y0) ((Zk a b x0 y0 2).fst) =
      ((Zk a b x0 y0 2).fst - (Zk a b x0 y0 (m-1)).fst) /
        ((Bk a b x0 y0 2).fst - (Bk a b x0 y0 (m-1)).fst) := by
    rw [hym1, hxm1, hnegY]
    unfold WeierstrassCurve.Affine.slope
    rw [if_neg (by intro h0; exact hx2ne (sub_eq_zero.mpr h0.symm))]
    field_simp [hx2ne]
    rw [div_eq_iff (sub_ne_zero.mpr (sub_ne_zero.mp hx2ne).symm)]
    ring
  rw [hxmp1, hxm1]
  have haddX : (shortCurve a b).toAffine.addX x0 (Bk a b x0 y0 2).fst
      ((shortCurve a b).toAffine.slope x0 (Bk a b x0 y0 2).fst ((shortCurve a b).toAffine.negY x0 y0) ((Zk a b x0 y0 2).fst)) = x0 := by
    rwa [hxn2', hyn2'] at hxcoord
  rw [hslope_eq] at haddX
  simp [WeierstrassCurve.Affine.addX, shortCurve] at haddX
  rw [hxm1] at haddX
  linear_combination -haddX

end Transfer

section XStep

variable {K : Type*} [Field K] {a b x0 y0 : K}

set_option maxHeartbeats 1600000 in
/-- The right-hand side identification used in the `x`-step: `-4yS·Zk_k/(xS-Bk_k)²`
    equals the `Bk_recurrence` right-hand side. -/
lemma neg_four_ysZk (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {k : ℕ}
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0) :
    -4 * yS a x0 y0 * Zk a b x0 y0 k * ((xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 =
      -(WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2) *
        ((WS a b x0 y0 ((k : ℤ) + 1)) ^ 2)⁻¹ * ((WS a b x0 y0 ((k : ℤ) - 1)) ^ 2)⁻¹ := by
  have ht2 : WS a b x0 y0 2 = 2 * yS a x0 y0 := by simp [WS]
  have hinv2S : (2 : K[ε]) * (2 : K[ε])⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by rw [two_fst_dn]; exact h2ne)
  have hinv_k : WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 (k : ℤ))⁻¹ = 1 :=
    TrivSqZeroExt.mul_inv_cancel (by rw [WS_fst]; exact hψk)
  have hyS2 : yS a x0 y0 = WS a b x0 y0 2 * (2 : K[ε])⁻¹ := by
    rw [ht2]
    linear_combination -(yS a x0 y0) * hinv2S
  have hsubm : xS x0 - Bk a b x0 y0 k =
      WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1) *
        ((WS a b x0 y0 (k : ℤ)) ^ 2)⁻¹ := by
    rw [Bk_eq heq h2y hψk]
    ring
  have hsubm_inv : (xS x0 - Bk a b x0 y0 k)⁻¹ =
      (WS a b x0 y0 (k : ℤ)) ^ 2 *
        (WS a b x0 y0 ((k : ℤ) + 1) * WS a b x0 y0 ((k : ℤ) - 1))⁻¹ := by
    rw [hsubm, TrivSqZeroExt.mul_inv_rev,
      TrivSqZeroExt.inv_inv (by
        rw [TrivSqZeroExt.fst_pow, WS_fst]; exact pow_ne_zero 2 hψk)]
  have hZkform : Zk a b x0 y0 k =
      WS a b x0 y0 (2 * (k : ℤ)) * (2 * (WS a b x0 y0 (k : ℤ)) ^ 4)⁻¹ := rfl
  have hinvpow : ∀ (z : K[ε]) (n : ℕ), (z ^ n)⁻¹ = (z⁻¹) ^ n := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', TrivSqZeroExt.mul_inv_rev, ih, pow_succ']
        exact mul_comm _ _
  rw [hZkform, hyS2, hsubm_inv, TrivSqZeroExt.mul_inv_rev, hinvpow, hinvpow, hinvpow,
    mul_pow, TrivSqZeroExt.mul_inv_rev]
  linear_combination
    (-(WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2 *
      ((WS a b x0 y0 ((k : ℤ) + 1))⁻¹) ^ 2 * ((WS a b x0 y0 ((k : ℤ) - 1))⁻¹) ^ 2 *
      (2 * (2 : K[ε])⁻¹ + 1) * (WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 (k : ℤ))⁻¹) ^ 4)) *
      hinv2S +
    (-(WS a b x0 y0 (2 * (k : ℤ)) * WS a b x0 y0 2 *
      ((WS a b x0 y0 ((k : ℤ) + 1))⁻¹) ^ 2 * ((WS a b x0 y0 ((k : ℤ) - 1))⁻¹) ^ 2 *
      ((WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 (k : ℤ))⁻¹) ^ 3 +
        (WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 (k : ℤ))⁻¹) ^ 2 +
        (WS a b x0 y0 (k : ℤ) * (WS a b x0 y0 (k : ℤ))⁻¹) + 1))) * hinv_k

/-- Generalized bridged invariant step: chord from `(Bk_m, Zk_m)` with slope point
    `(Bk_s, Zk_s)` (any `s` with curve + invariant data). Coefficients solved in sympy. -/
lemma invariant_step_gen_s (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {m s : ℕ} {lam : K[ε]}
    (hDm : (Bk a b x0 y0 m).snd * y0 = (m : K) * (Zk a b x0 y0 m).fst)
    (hDs : (Bk a b x0 y0 s).snd * y0 = (s : K) * (Zk a b x0 y0 s).fst)
    (hcurveS : (Zk a b x0 y0 m) ^ 2 =
      (Bk a b x0 y0 m) ^ 3 + inl a * (Bk a b x0 y0 m) + inl b)
    (hcurveS' : (Zk a b x0 y0 s) ^ 2 =
      (Bk a b x0 y0 s) ^ 3 + inl a * (Bk a b x0 y0 s) + inl b)
    (hslopeS : lam * (Bk a b x0 y0 s - Bk a b x0 y0 m) =
      Zk a b x0 y0 s - Zk a b x0 y0 m)
    (hηm : (Zk a b x0 y0 m).fst ≠ 0) (hηs : (Zk a b x0 y0 s).fst ≠ 0)
    (hξ : (Bk a b x0 y0 s).fst - (Bk a b x0 y0 m).fst ≠ 0) :
    (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 s).snd * y0 =
      ((m + s : ℕ) : K) * (lam * (Bk a b x0 y0 m -
        (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 s)) - Zk a b x0 y0 m).fst := by
  have hcurveK : (Zk a b x0 y0 m).fst ^ 2 =
      (Bk a b x0 y0 m).fst ^ 3 + a * (Bk a b x0 y0 m).fst + b := by
    have h := congrArg TrivSqZeroExt.fst hcurveS
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl] at h
    exact h
  have hcurveKs : (Zk a b x0 y0 s).fst ^ 2 =
      (Bk a b x0 y0 s).fst ^ 3 + a * (Bk a b x0 y0 s).fst + b := by
    have h := congrArg TrivSqZeroExt.fst hcurveS'
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl] at h
    exact h
  have hcurveS_snd : 2 * (Zk a b x0 y0 m).fst * (Zk a b x0 y0 m).snd =
      (3 * (Bk a b x0 y0 m).fst ^ 2 + a) * (Bk a b x0 y0 m).snd := by
    have h := congrArg TrivSqZeroExt.snd hcurveS
    simp only [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, mul_zero, add_zero,
      zero_mul, Nat.pred_eq_sub_one, show (3 : ℕ) - 1 = 2 from rfl] at h
    linear_combination h
  have hcurveS_snd2 : 2 * (Zk a b x0 y0 s).fst * (Zk a b x0 y0 s).snd =
      (3 * (Bk a b x0 y0 s).fst ^ 2 + a) * (Bk a b x0 y0 s).snd := by
    have h := congrArg TrivSqZeroExt.snd hcurveS'
    simp only [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, smul_eq_mul, nsmul_eq_mul, op_smul_eq_smul, mul_zero, add_zero,
      zero_mul, Nat.pred_eq_sub_one, show (3 : ℕ) - 1 = 2 from rfl] at h
    linear_combination h
  have hslope0 : lam.fst * ((Bk a b x0 y0 s).fst - (Bk a b x0 y0 m).fst) =
      (Zk a b x0 y0 s).fst - (Zk a b x0 y0 m).fst := by
    have h := congrArg TrivSqZeroExt.fst hslopeS
    simpa [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub] using h
  have hslopeSnd : lam.fst * ((Bk a b x0 y0 s).snd - (Bk a b x0 y0 m).snd) +
        lam.snd * ((Bk a b x0 y0 s).fst - (Bk a b x0 y0 m).fst) =
      (Zk a b x0 y0 s).snd - (Zk a b x0 y0 m).snd := by
    have h := congrArg TrivSqZeroExt.snd hslopeS
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, smul_eq_mul, op_smul_eq_smul] at h
    linear_combination h
  have hek2p : 2 * y0 * (Zk a b x0 y0 m).snd =
      (m : K) * (3 * (Bk a b x0 y0 m).fst ^ 2 + a) := by
    have h0 : (Zk a b x0 y0 m).fst *
        (2 * y0 * (Zk a b x0 y0 m).snd - (m : K) * (3 * (Bk a b x0 y0 m).fst ^ 2 + a)) = 0 := by
      linear_combination y0 * hcurveS_snd + (3 * (Bk a b x0 y0 m).fst ^ 2 + a) * hDm
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hηm)
  have hek2ps : 2 * y0 * (Zk a b x0 y0 s).snd =
      (s : K) * (3 * (Bk a b x0 y0 s).fst ^ 2 + a) := by
    have h0 : (Zk a b x0 y0 s).fst *
        (2 * y0 * (Zk a b x0 y0 s).snd - (s : K) * (3 * (Bk a b x0 y0 s).fst ^ 2 + a)) = 0 := by
      linear_combination y0 * hcurveS_snd2 + (3 * (Bk a b x0 y0 s).fst ^ 2 + a) * hDs
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hηs)
  have hH : lam.fst * ((Zk a b x0 y0 s).fst + (Zk a b x0 y0 m).fst) =
      (Bk a b x0 y0 s).fst ^ 2 + (Bk a b x0 y0 s).fst * (Bk a b x0 y0 m).fst +
        (Bk a b x0 y0 m).fst ^ 2 + a := by
    have h0 : ((Bk a b x0 y0 s).fst - (Bk a b x0 y0 m).fst) *
        (lam.fst * ((Zk a b x0 y0 s).fst + (Zk a b x0 y0 m).fst) -
          ((Bk a b x0 y0 s).fst ^ 2 + (Bk a b x0 y0 s).fst * (Bk a b x0 y0 m).fst +
            (Bk a b x0 y0 m).fst ^ 2 + a)) = 0 := by
      linear_combination ((Zk a b x0 y0 s).fst + (Zk a b x0 y0 m).fst) * hslope0 +
        hcurveKs - hcurveK
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hξ)
  have hgoal : 2 * ((Bk a b x0 y0 s).fst - (Bk a b x0 y0 m).fst) *
      ((lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 s).snd * y0 -
        ((m + s : ℕ) : K) * (lam * (Bk a b x0 y0 m -
          (lam ^ 2 - Bk a b x0 y0 m - Bk a b x0 y0 s)) - Zk a b x0 y0 m).fst) = 0 := by
    simp only [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub,
      TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_pow, smul_eq_mul,
      op_smul_eq_smul, Nat.cast_add]
    linear_combination
      (-2 * (s : K) * ((Bk a b x0 y0 m).fst - (Bk a b x0 y0 s).fst) +
        2 * ((m : K) + (s : K)) * lam.fst ^ 2) * hslope0 +
        (4 * lam.fst * y0) * hslopeSnd +
        (2 * (Bk a b x0 y0 m).fst - 2 * (Bk a b x0 y0 s).fst + 4 * lam.fst ^ 2) * hDm +
        (2 * (Bk a b x0 y0 m).fst - 2 * (Bk a b x0 y0 s).fst - 4 * lam.fst ^ 2) * hDs +
        (-2 * lam.fst) * hek2p +
        (2 * lam.fst) * hek2ps +
        (2 * ((m : K) - (s : K)) * lam.fst) * hH
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgoal).resolve_left (mul_ne_zero h2ne hξ))

/-- Curve + tangent-invariant package for `(Bk_k, Zk_k)`. -/
def CurveInvBk (a b x0 y0 : K) (k : ℕ) : Prop :=
  (Zk a b x0 y0 k) ^ 2 = (Bk a b x0 y0 k) ^ 3 + inl a * (Bk a b x0 y0 k) + inl b ∧
    (Bk a b x0 y0 k).snd * y0 = (k : K) * (Zk a b x0 y0 k).fst

/-- Production data for `(Bk_k, Zk_k)` as the chord of `(Bk_{k-1}, Zk_{k-1})` with `P_ε`. -/
def ProdBk (a b x0 y0 : K) (k : ℕ) : Prop :=
  ∃ lamP : K[ε], lamP * (Bk a b x0 y0 (k - 1) - xS x0) = Zk a b x0 y0 (k - 1) - yS a x0 y0 ∧
    Bk a b x0 y0 k = lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1) ∧
    Zk a b x0 y0 k = lamP * (xS x0 - Bk a b x0 y0 k) - yS a x0 y0

set_option maxHeartbeats 3200000 in
/-- Standard step `k → k+1` for `Bk/Zk`, given production data at `k`
    (subtraction-consistency route, as in `triple_all`). -/
lemma step_std (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0)
    (hψ2k : ((shortCurve a b).ψ (2 * (k : ℤ))).evalEval x0 y0 ≠ 0)
    (hcurve : (Zk a b x0 y0 k) ^ 2 =
      (Bk a b x0 y0 k) ^ 3 + inl a * (Bk a b x0 y0 k) + inl b)
    (hDk : (Bk a b x0 y0 k).snd * y0 = (k : K) * (Zk a b x0 y0 k).fst)
    (hprod : ProdBk a b x0 y0 k) :
    CurveInvBk a b x0 y0 (k + 1) ∧ ProdBk a b x0 y0 (k + 1) := by
  obtain ⟨lamP, hslopeP, hx3P, hy3P⟩ := hprod
  -- ψ facts in nat-cast form
  have hψm1' : ((shortCurve a b).ψ (((k - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    have e : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    rw [e]
    exact hψm1
  have hψp1' : ((shortCurve a b).ψ (((k + 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    push_cast
    exact hψp1
  -- slope of the new chord
  have hdiffk_ne : (xS x0 - Bk a b x0 y0 k).fst ≠ 0 :=
    Bk_sub_fst_ne heq h2y hψm1 hψk hψp1
  have hslope : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
      (xS x0 - Bk a b x0 y0 k) = yS a x0 y0 - Zk a b x0 y0 k := by
    calc ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 k)
        = (yS a x0 y0 - Zk a b x0 y0 k) *
            ((xS x0 - Bk a b x0 y0 k)⁻¹ * (xS x0 - Bk a b x0 y0 k)) := by ring
      _ = yS a x0 y0 - Zk a b x0 y0 k := by
          rw [TrivSqZeroExt.inv_mul_cancel hdiffk_ne]; ring
  -- subtraction consistency: `lamMinus² - Bk_k - xS = Bk_{k-1}`
  have hdiffk1_ne : (Bk a b x0 y0 k - xS x0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_sub, xS_fst]
    intro hz
    apply hdiffk_ne
    rw [TrivSqZeroExt.fst_sub, xS_fst]
    linear_combination -hz
  have hu : ((lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1)) - xS x0) *
      ((Bk a b x0 y0 k - xS x0)⁻¹) = 1 := by
    rw [← hx3P]
    exact TrivSqZeroExt.mul_inv_cancel hdiffk1_ne
  obtain ⟨hx2eq, -⟩ := curve_sub_consistency (x₁ := xS x0) (y₁ := yS a x0 y0)
    (xq := Bk a b x0 y0 (k - 1)) (yq := Zk a b x0 y0 (k - 1))
    (lam := lamP) (u := (Bk a b x0 y0 k - xS x0)⁻¹) hslopeP hu
  have hy3P' : lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) - yS a x0 y0 =
      Zk a b x0 y0 k := by
    rw [← hx3P]
    exact hy3P.symm
  -- identify the second slope with `lamMinus`
  have hlam2eq : ((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
        yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹) =
      (-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ := by
    have hinv1 : (xS x0 - Bk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ = 1 :=
      TrivSqZeroExt.mul_inv_cancel hdiffk_ne
    have hinv2 : ((Bk a b x0 y0 k - xS x0)⁻¹) * (Bk a b x0 y0 k - xS x0) = 1 :=
      TrivSqZeroExt.inv_mul_cancel hdiffk1_ne
    have hA : (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
          yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)) *
        (xS x0 - Bk a b x0 y0 k) = -yS a x0 y0 - Zk a b x0 y0 k := by
      calc (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
            yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)) *
          (xS x0 - Bk a b x0 y0 k)
          = -(((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
              yS a x0 y0) + yS a x0 y0) *
            (((Bk a b x0 y0 k - xS x0)⁻¹) * (Bk a b x0 y0 k - xS x0))) := by ring
        _ = -yS a x0 y0 - Zk a b x0 y0 k := by
            rw [hinv2, hy3P']; ring
    have hB : ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (xS x0 - Bk a b x0 y0 k) = -yS a x0 y0 - Zk a b x0 y0 k := by
      calc ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 k)
          = (-yS a x0 y0 - Zk a b x0 y0 k) *
              ((xS x0 - Bk a b x0 y0 k)⁻¹ * (xS x0 - Bk a b x0 y0 k)) := by ring
        _ = -yS a x0 y0 - Zk a b x0 y0 k := by
            rw [TrivSqZeroExt.inv_mul_cancel hdiffk_ne]; ring
    have hmul : (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
          yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)) *
        (xS x0 - Bk a b x0 y0 k) =
      ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (xS x0 - Bk a b x0 y0 k) := by
      rw [hA, hB]
    calc ((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
          yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)
        = ((((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
            yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)) *
          (xS x0 - Bk a b x0 y0 k)) * (xS x0 - Bk a b x0 y0 k)⁻¹ := by
          linear_combination -((((lamP * (xS x0 -
            (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) - yS a x0 y0) + yS a x0 y0) *
            ((Bk a b x0 y0 k - xS x0)⁻¹))) * hinv1
      _ = (((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 k)) * (xS x0 - Bk a b x0 y0 k)⁻¹ := by
          rw [hmul]
      _ = (-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ := by
          linear_combination ((-yS a x0 y0 - Zk a b x0 y0 k) *
            (xS x0 - Bk a b x0 y0 k)⁻¹) * hinv1
  have hBkprev : Bk a b x0 y0 (k - 1) =
      ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
        Bk a b x0 y0 k - xS x0 := by
    have h := hx2eq
    change (((lamP * (xS x0 - (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1))) -
          yS a x0 y0) + yS a x0 y0) * ((Bk a b x0 y0 k - xS x0)⁻¹)) ^ 2 -
        (lamP ^ 2 - xS x0 - Bk a b x0 y0 (k - 1)) - xS x0 =
      Bk a b x0 y0 (k - 1) at h
    rw [hlam2eq, ← hx3P] at h
    exact h.symm
  -- (a) x-coordinate identification
  have ha : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
        Bk a b x0 y0 k - xS x0 = Bk a b x0 y0 (k + 1) := by
    have hBk_rec := Bk_recurrence heq h2y (k := k) (by omega) hψm1 hψp1
    have hRHS := neg_four_ysZk heq h2y h2ne hψk
    have hA : (((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          Bk a b x0 y0 k - xS x0) - Bk a b x0 y0 (k - 1) =
        -4 * yS a x0 y0 * Zk a b x0 y0 k * ((xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 := by
      rw [hBkprev]
      ring
    have hdiff : (((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          Bk a b x0 y0 k - xS x0) - Bk a b x0 y0 (k - 1) =
        Bk a b x0 y0 (k + 1) - Bk a b x0 y0 (k - 1) := by
      rw [hA, hRHS]
      exact hBk_rec.symm
    exact sub_left_inj.mp hdiff
  -- (b) y-coordinate identification
  have hb : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (Bk a b x0 y0 k - (((yS a x0 y0 - Zk a b x0 y0 k) *
          (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 - Bk a b x0 y0 k - xS x0)) - Zk a b x0 y0 k =
      Zk a b x0 y0 (k + 1) := by
    rw [ha]
    exact y_step heq h2y hk hψm1 hψk hψp1
  -- slope relation in `Bk_prod` form
  have hslope' : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
      (Bk a b x0 y0 k - xS x0) = Zk a b x0 y0 k - yS a x0 y0 := by
    have h := hslope
    linear_combination -h
  -- (c) curve equation
  have hb' : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k =
      Zk a b x0 y0 (k + 1) := by
    have h2 := hb
    rw [ha] at h2
    exact h2
  have hcurve_new : (Zk a b x0 y0 (k + 1)) ^ 2 =
      (Bk a b x0 y0 (k + 1)) ^ 3 + inl a * (Bk a b x0 y0 (k + 1)) + inl b := by
    have h2 : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
    have hchord := curve_add_chord (x₁ := xS x0) (y₁ := yS a x0 y0)
      (x₂ := Bk a b x0 y0 k) (y₂ := Zk a b x0 y0 k)
      (lam := (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹)
      (u := (Bk a b x0 y0 k - xS x0)⁻¹) h2 hcurve hslope'
      (TrivSqZeroExt.mul_inv_cancel hdiffk1_ne)
    have e2 : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          xS x0 - Bk a b x0 y0 k = Bk a b x0 y0 (k + 1) := by
      linear_combination ha
    have ey : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 (k + 1)) - yS a x0 y0 =
        Zk a b x0 y0 (k + 1) := by
      linear_combination hb' + hslope
    rw [e2, ey] at hchord
    exact hchord
  -- (d) invariant
  have hinv_new : (Bk a b x0 y0 (k + 1)).snd * y0 =
      (((k + 1 : ℕ)) : K) * (Zk a b x0 y0 (k + 1)).fst := by
    have h := invariant_step heq h2y h2ne hψm1 hψk hψp1 hψ2k hDk hcurve hslope
    rw [ha] at h
    have e2 : (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹ *
          (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k =
        Zk a b x0 y0 (k + 1) := by
      have h2 := hb
      rw [ha] at h2
      exact h2
    rw [e2] at h
    exact h
  refine ⟨⟨hcurve_new, hinv_new⟩, ?_⟩
  refine ⟨(yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹, ?_, ?_, ?_⟩
  · have e : k + 1 - 1 = k := by omega
    rw [e]
    exact hslope'
  · have e : k + 1 - 1 = k := by omega
    rw [e]
    linear_combination -ha
  · have h2 := hb
    rw [ha] at h2
    linear_combination -h2 - hslope

lemma curveInv_one (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    CurveInvBk a b x0 y0 1 := by
  obtain ⟨h1, h2, hcurve, hinv⟩ := triple_one heq h2y
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2]
    exact hcurve
  · rw [← h1, ← h2]
    exact hinv

lemma curveInv_two (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    CurveInvBk a b x0 y0 2 := by
  refine ⟨curve_two_BkZk heq h2y, ?_⟩
  have h := inv_two_BkZk heq h2y
  push_cast
  exact_mod_cast h

lemma prod_two (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0) :
    ProdBk a b x0 y0 2 := by
  obtain ⟨h1, h2, -, -⟩ := triple_one heq h2y
  refine ⟨lamT_dn a x0 y0, ?_, ?_, ?_⟩
  · show lamT_dn a x0 y0 * (Bk a b x0 y0 1 - xS x0) = Zk a b x0 y0 1 - yS a x0 y0
    rw [← h1, ← h2]
    simp
  · show Bk a b x0 y0 2 = lamT_dn a x0 y0 ^ 2 - xS x0 - Bk a b x0 y0 1
    rw [← h1]
    exact (tangent_x2 heq h2y).symm
  · show Zk a b x0 y0 2 = lamT_dn a x0 y0 * (xS x0 - Bk a b x0 y0 2) - yS a x0 y0
    have h := tangent_y2 heq h2y
    rw [tangent_x2 heq h2y] at h
    exact h.symm

/-- Bridge step `m → m+2` via the chord with `(Bk_2, Zk_2)`, given the two
    identification identities `(a')`, `(b')`. -/
lemma bridge1_step (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {m : ℕ}
    (hcurve_m : (Zk a b x0 y0 m) ^ 2 =
      (Bk a b x0 y0 m) ^ 3 + inl a * (Bk a b x0 y0 m) + inl b)
    (hD_m : (Bk a b x0 y0 m).snd * y0 = (m : K) * (Zk a b x0 y0 m).fst)
    (hξ : (Bk a b x0 y0 2 - Bk a b x0 y0 m).fst ≠ 0)
    (hηm : (Zk a b x0 y0 m).fst ≠ 0) (hη2 : (Zk a b x0 y0 2).fst ≠ 0)
    (ha' : Bk a b x0 y0 (m + 2) =
      ((Zk a b x0 y0 2 - Zk a b x0 y0 m) * (Bk a b x0 y0 2 - Bk a b x0 y0 m)⁻¹) ^ 2 -
        Bk a b x0 y0 m - Bk a b x0 y0 2)
    (hb' : Zk a b x0 y0 (m + 2) =
      ((Zk a b x0 y0 2 - Zk a b x0 y0 m) * (Bk a b x0 y0 2 - Bk a b x0 y0 m)⁻¹) *
        (Bk a b x0 y0 m - Bk a b x0 y0 (m + 2)) - Zk a b x0 y0 m) :
    CurveInvBk a b x0 y0 (m + 2) := by
  set lam2 : K[ε] := (Zk a b x0 y0 2 - Zk a b x0 y0 m) *
    (Bk a b x0 y0 2 - Bk a b x0 y0 m)⁻¹ with hlam2def
  have hslopeS : lam2 * (Bk a b x0 y0 2 - Bk a b x0 y0 m) =
      Zk a b x0 y0 2 - Zk a b x0 y0 m := by
    calc lam2 * (Bk a b x0 y0 2 - Bk a b x0 y0 m)
        = (Zk a b x0 y0 2 - Zk a b x0 y0 m) *
            ((Bk a b x0 y0 2 - Bk a b x0 y0 m)⁻¹ *
              (Bk a b x0 y0 2 - Bk a b x0 y0 m)) := by ring
      _ = Zk a b x0 y0 2 - Zk a b x0 y0 m := by
          rw [TrivSqZeroExt.inv_mul_cancel hξ]; ring
  obtain ⟨hcurve2', hD2⟩ := curveInv_two heq h2y
  have hD2' : (Bk a b x0 y0 2).snd * y0 = 2 * (Zk a b x0 y0 2).fst := by
    simpa using hD2
  have hξ' : (Bk a b x0 y0 2).fst - (Bk a b x0 y0 m).fst ≠ 0 := by
    simpa [TrivSqZeroExt.fst_sub] using hξ
  have hcurve_new : (Zk a b x0 y0 (m + 2)) ^ 2 =
      (Bk a b x0 y0 (m + 2)) ^ 3 + inl a * (Bk a b x0 y0 (m + 2)) + inl b := by
    have hchord := curve_add_chord hcurve_m hcurve2' hslopeS
      (TrivSqZeroExt.mul_inv_cancel hξ)
    rw [← ha', ← hb'] at hchord
    exact hchord
  have hinv_new : (Bk a b x0 y0 (m + 2)).snd * y0 =
      ((m + 2 : ℕ) : K) * (Zk a b x0 y0 (m + 2)).fst := by
    have h := invariant_step_gen heq h2y h2ne hD_m hD2' hcurve_m hcurve2' hslopeS
      hηm hη2 hξ'
    rw [← ha', ← hb'] at h
    exact h
  exact ⟨hcurve_new, hinv_new⟩

/-- Bridge step `m → m+3` via the chord with `(Bk_3, Zk_3)`, given the two
    identification identities `(a'')`, `(b'')`. -/
lemma bridge2_step (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {m : ℕ}
    (hcurve_m : (Zk a b x0 y0 m) ^ 2 =
      (Bk a b x0 y0 m) ^ 3 + inl a * (Bk a b x0 y0 m) + inl b)
    (hD_m : (Bk a b x0 y0 m).snd * y0 = (m : K) * (Zk a b x0 y0 m).fst)
    (hcurve_3 : (Zk a b x0 y0 3) ^ 2 =
      (Bk a b x0 y0 3) ^ 3 + inl a * (Bk a b x0 y0 3) + inl b)
    (hD_3 : (Bk a b x0 y0 3).snd * y0 = (3 : K) * (Zk a b x0 y0 3).fst)
    (hξ : (Bk a b x0 y0 3 - Bk a b x0 y0 m).fst ≠ 0)
    (hηm : (Zk a b x0 y0 m).fst ≠ 0) (hη3 : (Zk a b x0 y0 3).fst ≠ 0)
    (ha'' : Bk a b x0 y0 (m + 3) =
      ((Zk a b x0 y0 3 - Zk a b x0 y0 m) * (Bk a b x0 y0 3 - Bk a b x0 y0 m)⁻¹) ^ 2 -
        Bk a b x0 y0 m - Bk a b x0 y0 3)
    (hb'' : Zk a b x0 y0 (m + 3) =
      ((Zk a b x0 y0 3 - Zk a b x0 y0 m) * (Bk a b x0 y0 3 - Bk a b x0 y0 m)⁻¹) *
        (Bk a b x0 y0 m - Bk a b x0 y0 (m + 3)) - Zk a b x0 y0 m) :
    CurveInvBk a b x0 y0 (m + 3) := by
  set lam3 : K[ε] := (Zk a b x0 y0 3 - Zk a b x0 y0 m) *
    (Bk a b x0 y0 3 - Bk a b x0 y0 m)⁻¹ with hlam3def
  have hslopeS : lam3 * (Bk a b x0 y0 3 - Bk a b x0 y0 m) =
      Zk a b x0 y0 3 - Zk a b x0 y0 m := by
    calc lam3 * (Bk a b x0 y0 3 - Bk a b x0 y0 m)
        = (Zk a b x0 y0 3 - Zk a b x0 y0 m) *
            ((Bk a b x0 y0 3 - Bk a b x0 y0 m)⁻¹ *
              (Bk a b x0 y0 3 - Bk a b x0 y0 m)) := by ring
      _ = Zk a b x0 y0 3 - Zk a b x0 y0 m := by
          rw [TrivSqZeroExt.inv_mul_cancel hξ]; ring
  have hξ' : (Bk a b x0 y0 3).fst - (Bk a b x0 y0 m).fst ≠ 0 := by
    simpa [TrivSqZeroExt.fst_sub] using hξ
  have hcurve_new : (Zk a b x0 y0 (m + 3)) ^ 2 =
      (Bk a b x0 y0 (m + 3)) ^ 3 + inl a * (Bk a b x0 y0 (m + 3)) + inl b := by
    have hchord := curve_add_chord hcurve_m hcurve_3 hslopeS
      (TrivSqZeroExt.mul_inv_cancel hξ)
    rw [← ha'', ← hb''] at hchord
    exact hchord
  have hinv_new : (Bk a b x0 y0 (m + 3)).snd * y0 =
      ((m + 3 : ℕ) : K) * (Zk a b x0 y0 (m + 3)).fst := by
    have h := invariant_step_gen_s heq h2y h2ne hD_m hD_3 hcurve_m hcurve_3 hslopeS
      hηm hη3 hξ'
    rw [← ha'', ← hb''] at h
    exact h
  exact ⟨hcurve_new, hinv_new⟩

set_option maxHeartbeats 3200000 in
/-- Bootstrap step `k → k+1` given the `lamM²` identity at `k`
    (used at `k ≡ 2 (mod d)`, where production data is unavailable). -/
lemma step_via_lamM (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hψm1 : ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0)
    (hψk : ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0)
    (hψp1 : ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0)
    (hψ2k : ((shortCurve a b).ψ (2 * (k : ℤ))).evalEval x0 y0 ≠ 0)
    (hcurve : (Zk a b x0 y0 k) ^ 2 =
      (Bk a b x0 y0 k) ^ 3 + inl a * (Bk a b x0 y0 k) + inl b)
    (hDk : (Bk a b x0 y0 k).snd * y0 = (k : K) * (Zk a b x0 y0 k).fst)
    (hlamM : ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
        Bk a b x0 y0 k - xS x0 = Bk a b x0 y0 (k - 1)) :
    CurveInvBk a b x0 y0 (k + 1) ∧ ProdBk a b x0 y0 (k + 1) := by
  have hdiffk_ne : (xS x0 - Bk a b x0 y0 k).fst ≠ 0 :=
    Bk_sub_fst_ne heq h2y hψm1 hψk hψp1
  have hslope : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
      (xS x0 - Bk a b x0 y0 k) = yS a x0 y0 - Zk a b x0 y0 k := by
    calc ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 k)
        = (yS a x0 y0 - Zk a b x0 y0 k) *
            ((xS x0 - Bk a b x0 y0 k)⁻¹ * (xS x0 - Bk a b x0 y0 k)) := by ring
      _ = yS a x0 y0 - Zk a b x0 y0 k := by
          rw [TrivSqZeroExt.inv_mul_cancel hdiffk_ne]; ring
  have hdiffk1_ne : (Bk a b x0 y0 k - xS x0).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_sub, xS_fst]
    intro hz
    apply hdiffk_ne
    rw [TrivSqZeroExt.fst_sub, xS_fst]
    linear_combination -hz
  -- (a) x-coordinate identification via `lamM²`
  have ha : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
        Bk a b x0 y0 k - xS x0 = Bk a b x0 y0 (k + 1) := by
    have hBk_rec := Bk_recurrence heq h2y (k := k) (by omega) hψm1 hψp1
    have hRHS := neg_four_ysZk heq h2y h2ne hψk
    have hA : (((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          Bk a b x0 y0 k - xS x0) - Bk a b x0 y0 (k - 1) =
        -4 * yS a x0 y0 * Zk a b x0 y0 k * ((xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 := by
      rw [← hlamM]
      ring
    have hdiff : (((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          Bk a b x0 y0 k - xS x0) - Bk a b x0 y0 (k - 1) =
        Bk a b x0 y0 (k + 1) - Bk a b x0 y0 (k - 1) := by
      rw [hA, hRHS]
      exact hBk_rec.symm
    exact sub_left_inj.mp hdiff
  -- (b) y-coordinate identification
  have hb : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (Bk a b x0 y0 k - (((yS a x0 y0 - Zk a b x0 y0 k) *
          (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 - Bk a b x0 y0 k - xS x0)) - Zk a b x0 y0 k =
      Zk a b x0 y0 (k + 1) := by
    rw [ha]
    exact y_step heq h2y hk hψm1 hψk hψp1
  have hslope' : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
      (Bk a b x0 y0 k - xS x0) = Zk a b x0 y0 k - yS a x0 y0 := by
    linear_combination -hslope
  -- (c) curve equation
  have hb' : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
        (Bk a b x0 y0 k - Bk a b x0 y0 (k + 1)) - Zk a b x0 y0 k =
      Zk a b x0 y0 (k + 1) := by
    have h2 := hb
    rw [ha] at h2
    exact h2
  have hcurve_new : (Zk a b x0 y0 (k + 1)) ^ 2 =
      (Bk a b x0 y0 (k + 1)) ^ 3 + inl a * (Bk a b x0 y0 (k + 1)) + inl b := by
    have h2 : (yS a x0 y0) ^ 2 = (xS x0) ^ 3 + inl a * xS x0 + inl b := yS_sq heq h2y
    have hchord := curve_add_chord (x₁ := xS x0) (y₁ := yS a x0 y0)
      (x₂ := Bk a b x0 y0 k) (y₂ := Zk a b x0 y0 k)
      (lam := (yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹)
      (u := (Bk a b x0 y0 k - xS x0)⁻¹) h2 hcurve hslope'
      (TrivSqZeroExt.mul_inv_cancel hdiffk1_ne)
    have e2 : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
          xS x0 - Bk a b x0 y0 k = Bk a b x0 y0 (k + 1) := by
      linear_combination ha
    have ey : ((yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) *
          (xS x0 - Bk a b x0 y0 (k + 1)) - yS a x0 y0 =
        Zk a b x0 y0 (k + 1) := by
      linear_combination hb' + hslope
    rw [e2, ey] at hchord
    exact hchord
  -- (d) invariant
  have hinv_new : (Bk a b x0 y0 (k + 1)).snd * y0 =
      (((k + 1 : ℕ)) : K) * (Zk a b x0 y0 (k + 1)).fst := by
    have h := invariant_step heq h2y h2ne hψm1 hψk hψp1 hψ2k hDk hcurve hslope
    rw [ha] at h
    rw [hb'] at h
    exact h
  refine ⟨⟨hcurve_new, hinv_new⟩, ?_⟩
  refine ⟨(yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹, ?_, ?_, ?_⟩
  · have e : k + 1 - 1 = k := by omega
    rw [e]
    exact hslope'
  · have e : k + 1 - 1 = k := by omega
    rw [e]
    linear_combination -ha
  · linear_combination -hb' - hslope

set_option maxHeartbeats 3200000 in
/-- Bridged induction: curve + invariant at every `m ≤ B` not divisible by `d`,
    plus production data away from the bridge residues. The five identity inputs
    `(a')`, `(b')`, `(a'')`, `(b'')`, `lamM²` are taken as hypotheses. -/
lemma curveInv_all (heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b) (h2y : (2 : K) * y0 ≠ 0)
    (h2ne : (2 : K) ≠ 0) {d B : ℕ} (hd5 : 5 ≤ d) (hdodd : Odd d)
    (hns : (shortCurve a b).toAffine.Nonsingular x0 y0)
    (hord : addOrderOf (shortP a b x0 y0 hns) = d)
    (hψne : ∀ j : ℤ, ¬((d : ℤ) ∣ j) → ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0)
    (hb1 : ∀ j : ℕ, 1 ≤ j →
      Bk a b x0 y0 (j * d + 1) =
        ((Zk a b x0 y0 2 - Zk a b x0 y0 (j * d - 1)) *
          (Bk a b x0 y0 2 - Bk a b x0 y0 (j * d - 1))⁻¹) ^ 2 -
          Bk a b x0 y0 (j * d - 1) - Bk a b x0 y0 2)
    (hb1y : ∀ j : ℕ, 1 ≤ j →
      Zk a b x0 y0 (j * d + 1) =
        ((Zk a b x0 y0 2 - Zk a b x0 y0 (j * d - 1)) *
          (Bk a b x0 y0 2 - Bk a b x0 y0 (j * d - 1))⁻¹) *
          (Bk a b x0 y0 (j * d - 1) - Bk a b x0 y0 (j * d + 1)) -
          Zk a b x0 y0 (j * d - 1))
    (hb2 : ∀ j : ℕ, 1 ≤ j →
      Bk a b x0 y0 (j * d + 2) =
        ((Zk a b x0 y0 3 - Zk a b x0 y0 (j * d - 1)) *
          (Bk a b x0 y0 3 - Bk a b x0 y0 (j * d - 1))⁻¹) ^ 2 -
          Bk a b x0 y0 (j * d - 1) - Bk a b x0 y0 3)
    (hb2y : ∀ j : ℕ, 1 ≤ j →
      Zk a b x0 y0 (j * d + 2) =
        ((Zk a b x0 y0 3 - Zk a b x0 y0 (j * d - 1)) *
          (Bk a b x0 y0 3 - Bk a b x0 y0 (j * d - 1))⁻¹) *
          (Bk a b x0 y0 (j * d - 1) - Bk a b x0 y0 (j * d + 2)) -
          Zk a b x0 y0 (j * d - 1))
    (hlamM : ∀ k : ℕ, 2 ≤ k →
      ((shortCurve a b).ψ ((k : ℤ) - 1)).evalEval x0 y0 ≠ 0 →
      ((shortCurve a b).ψ (k : ℤ)).evalEval x0 y0 ≠ 0 →
      ((shortCurve a b).ψ ((k : ℤ) + 1)).evalEval x0 y0 ≠ 0 →
      (Zk a b x0 y0 k) ^ 2 =
        (Bk a b x0 y0 k) ^ 3 + inl a * (Bk a b x0 y0 k) + inl b →
      ((-yS a x0 y0 - Zk a b x0 y0 k) * (xS x0 - Bk a b x0 y0 k)⁻¹) ^ 2 -
        Bk a b x0 y0 k - xS x0 = Bk a b x0 y0 (k - 1)) :
    ∀ m : ℕ, 1 ≤ m → m ≤ B → ¬ (d ∣ m) →
      CurveInvBk a b x0 y0 m ∧ (m = 2 ∨ 3 ≤ m % d → ProdBk a b x0 y0 m) := by
  have hψnat : ∀ t : ℕ, ¬ (d ∣ t) →
      ((shortCurve a b).ψ (t : ℤ)).evalEval x0 y0 ≠ 0 := by
    intro t ht
    apply hψne
    exact_mod_cast ht
  have hψof : ∀ t : ℕ, (∃ Q s : ℕ, t = Q * d + s ∧ 0 < s ∧ s < d) →
      ((shortCurve a b).ψ (t : ℤ)).evalEval x0 y0 ≠ 0 := by
    intro t htex
    obtain ⟨Q, s, ht_eq, hs0, hslt⟩ := htex
    apply hψnat
    intro hdvd
    rw [ht_eq] at hdvd
    have h1 : d ∣ Q * d := ⟨Q, mul_comm Q d⟩
    have h2 : d ∣ s := by
      have h := Nat.dvd_sub hdvd h1
      have e : Q * d + s - Q * d = s := by omega
      rwa [e] at h
    exact absurd h2 (Nat.not_dvd_of_pos_of_lt hs0 hslt)
  have hdvd2 : ∀ t : ℕ, ¬ (d ∣ t) → ¬ (d ∣ 2 * t) := by
    intro t ht ⟨c, hc⟩
    apply ht
    obtain ⟨td, htd⟩ := hdodd
    have hceven : Even c := by
      have h1 : Even (c * d) := ⟨t, by rw [mul_comm c d, ← hc]; ring⟩
      rcases (Nat.even_mul.mp h1) with h | h
      · exact h
      · obtain ⟨u, hu⟩ := h
        omega
    obtain ⟨c', hc'⟩ := hceven
    have hc2 : 2 * t = 2 * (c' * d) := by
      rw [hc, hc']
      ring
    exact ⟨c', by rw [mul_comm d c']; omega⟩
  have hdvd_jdm1 : ∀ j : ℕ, 1 ≤ j → 5 ≤ d → ¬ (d ∣ j * d - 1) := by
    intro j hj hd5' hdvd
    have h1 : d ∣ j * d := ⟨j, mul_comm j d⟩
    have h2 : d ∣ 1 := by
      have h := Nat.dvd_sub h1 hdvd
      have e : j * d - (j * d - 1) = 1 := by
        have hpos : 1 ≤ j * d := Nat.mul_pos hj (by omega)
        omega
      rwa [e] at h
    have hle := Nat.le_of_dvd (by norm_num) h2
    omega
  have hdP : (d : ℤ) • shortP a b x0 y0 hns = 0 := by
    have h1 : (d : ℕ) • shortP a b x0 y0 hns = 0 := by
      rw [← hord]; exact addOrderOf_nsmul_eq_zero _
    exact_mod_cast h1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmB hmdvd
    by_cases hm1' : m = 1
    · subst hm1'
      refine ⟨curveInv_one heq h2y, ?_⟩
      rintro (h | h)
      · omega
      · have e : (1 : ℕ) % d = 1 := Nat.mod_eq_of_lt (by omega)
        rw [e] at h
        omega
    by_cases hm2' : m = 2
    · subst hm2'
      exact ⟨curveInv_two heq h2y, fun _ => prod_two heq h2y⟩
    have hm3 : 3 ≤ m := by omega
    obtain ⟨q, r, hmr, hrlt⟩ : ∃ q r : ℕ, m = q * d + r ∧ r < d :=
      ⟨m / d, m % d, by
        have h := (Nat.div_add_mod m d).symm
        rwa [mul_comm d (m / d)] at h, Nat.mod_lt _ (by omega)⟩
    have hr0 : r ≠ 0 := by
      intro hr0
      apply hmdvd
      exact ⟨q, by rw [hmr, hr0, add_zero, mul_comm]⟩
    have hmod : m % d = r := by
      rw [hmr, Nat.add_comm (q * d) r, Nat.mul_comm q d, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hrlt]
    -- ψ-nonvanishing at residue-shifted indices
    have hψm : ((shortCurve a b).ψ (m : ℤ)).evalEval x0 y0 ≠ 0 := hψnat m hmdvd
    by_cases hr1 : r = 1
    · -- bridge1: m = q*d+1, q ≥ 1
      have hq1 : 1 ≤ q := by
        by_contra hc
        push_neg at hc
        interval_cases q
        simp at hmr
        omega
      have hqd : 5 ≤ q * d := by
        calc (5 : ℕ) = 1 * 5 := by norm_num
          _ ≤ q * d := Nat.mul_le_mul hq1 hd5
      have hmeq : m = q * d + 1 := by omega
      have hmlt : q * d - 1 < m := by omega
      have hIH := ih (q * d - 1) hmlt (by omega) (by omega) (hdvd_jdm1 q hq1 hd5)
      obtain ⟨hcurve_m, hD_m⟩ := hIH.1
      have hψqm1 : ((shortCurve a b).ψ (((q * d - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 :=
        hψof _ ⟨q - 1, d - 1, by
          obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, one_mul]
          omega, by omega, by omega⟩
      have hψ2qm1 : ((shortCurve a b).ψ (2 * (((q * d - 1 : ℕ)) : ℤ))).evalEval x0 y0 ≠ 0 := by
        have h := hψnat (2 * (q * d - 1)) (hdvd2 _ (hdvd_jdm1 q hq1 hd5))
        have e : (((2 * (q * d - 1) : ℕ)) : ℤ) = 2 * (((q * d - 1 : ℕ)) : ℤ) := by push_cast; ring
        rwa [e] at h
      have hηm : (Zk a b x0 y0 (q * d - 1)).fst ≠ 0 := by
        rw [Zk_fst]
        exact mul_ne_zero hψ2qm1 (inv_ne_zero (mul_ne_zero h2ne (pow_ne_zero 4 hψqm1)))
      have hψ4 : ((shortCurve a b).ψ (4 : ℤ)).evalEval x0 y0 ≠ 0 := by
        have h := hψof 4 ⟨0, 4, by ring, by omega, by omega⟩
        simpa using h
      have hψ2 : ((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0 ≠ 0 := by
        rw [shortCurve_ψ₂_evalEval]
        exact h2y
      have hη2 : (Zk a b x0 y0 2).fst ≠ 0 := by
        rw [Zk_fst]
        have e1 : ((2 : ℕ) : ℤ) = 2 := by norm_num
        rw [e1]
        exact mul_ne_zero hψ4 (inv_ne_zero (mul_ne_zero h2ne (pow_ne_zero 4 hψ2)))
      have hξ : (Bk a b x0 y0 2 - Bk a b x0 y0 (q * d - 1)).fst ≠ 0 :=
        Bk_two_sub_fst_ne heq h2y hd5 hns hord hψne hq1
      have ha' : Bk a b x0 y0 (q * d - 1 + 2) =
          ((Zk a b x0 y0 2 - Zk a b x0 y0 (q * d - 1)) *
            (Bk a b x0 y0 2 - Bk a b x0 y0 (q * d - 1))⁻¹) ^ 2 -
            Bk a b x0 y0 (q * d - 1) - Bk a b x0 y0 2 := by
        have e : q * d - 1 + 2 = q * d + 1 := by omega
        rw [e]
        exact hb1 q hq1
      have hb' : Zk a b x0 y0 (q * d - 1 + 2) =
          ((Zk a b x0 y0 2 - Zk a b x0 y0 (q * d - 1)) *
            (Bk a b x0 y0 2 - Bk a b x0 y0 (q * d - 1))⁻¹) *
            (Bk a b x0 y0 (q * d - 1) - Bk a b x0 y0 (q * d - 1 + 2)) -
            Zk a b x0 y0 (q * d - 1) := by
        have e : q * d - 1 + 2 = q * d + 1 := by omega
        rw [e]
        exact hb1y q hq1
      have hres := bridge1_step heq h2y h2ne hcurve_m hD_m hξ hηm hη2 ha' hb'
      rw [show q * d - 1 + 2 = q * d + 1 from by omega] at hres
      rw [hmeq]
      refine ⟨hres, ?_⟩
      rintro (h | h)
      · omega
      · have e : (q * d + 1) % d = 1 := by rw [← hmeq, hmod, hr1]
        rw [e] at h
        omega
    by_cases hr2 : r = 2
    · -- bridge2: m = q*d+2, q ≥ 1 (q=0 gives m=2)
      have hq1 : 1 ≤ q := by
        by_contra hc
        push_neg at hc
        interval_cases q
        simp at hmr
        omega
      have hqd : 5 ≤ q * d := by
        calc (5 : ℕ) = 1 * 5 := by norm_num
          _ ≤ q * d := Nat.mul_le_mul hq1 hd5
      have hmeq : m = q * d + 2 := by omega
      have hmlt : q * d - 1 < m := by omega
      have hIH := ih (q * d - 1) hmlt (by omega) (by omega) (hdvd_jdm1 q hq1 hd5)
      obtain ⟨hcurve_m, hD_m⟩ := hIH.1
      have hIH3 := ih 3 (by omega) (by norm_num) (by omega) (by
        intro hdvd
        have hle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
        omega)
      obtain ⟨hcurve_3, hD_3⟩ := hIH3.1
      have hD_3' : (Bk a b x0 y0 3).snd * y0 = (3 : K) * (Zk a b x0 y0 3).fst := by
        simpa using hD_3
      have hψqm1 : ((shortCurve a b).ψ (((q * d - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 :=
        hψof _ ⟨q - 1, d - 1, by
          obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, one_mul]
          omega, by omega, by omega⟩
      have hψ2qm1 : ((shortCurve a b).ψ (2 * (((q * d - 1 : ℕ)) : ℤ))).evalEval x0 y0 ≠ 0 := by
        have h := hψnat (2 * (q * d - 1)) (hdvd2 _ (hdvd_jdm1 q hq1 hd5))
        have e : (((2 * (q * d - 1) : ℕ)) : ℤ) = 2 * (((q * d - 1 : ℕ)) : ℤ) := by push_cast; ring
        rwa [e] at h
      have hηm : (Zk a b x0 y0 (q * d - 1)).fst ≠ 0 := by
        rw [Zk_fst]
        exact mul_ne_zero hψ2qm1 (inv_ne_zero (mul_ne_zero h2ne (pow_ne_zero 4 hψqm1)))
      have hψ6 : ((shortCurve a b).ψ (6 : ℤ)).evalEval x0 y0 ≠ 0 := by
        have h : ((shortCurve a b).ψ (((6 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
          by_cases hd5' : d = 5
          · exact hψof 6 ⟨1, 1, by omega, by norm_num, by rw [hd5']; norm_num⟩
          · obtain ⟨td, htd⟩ := hdodd
            have hd7 : 7 ≤ d := by omega
            exact hψof 6 ⟨0, 6, by ring, by omega, by omega⟩
        simpa using h
      have hψ3 : ((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0 ≠ 0 := by
        have h := hψof 3 ⟨0, 3, by ring, by omega, by omega⟩
        simpa using h
      have hη3 : (Zk a b x0 y0 3).fst ≠ 0 := by
        rw [Zk_fst]
        have e1 : ((3 : ℕ) : ℤ) = 3 := by norm_num
        have e2 : (2 : ℤ) * (3 : ℤ) = 6 := by norm_num
        rw [e1, e2]
        exact mul_ne_zero hψ6 (inv_ne_zero (mul_ne_zero h2ne (pow_ne_zero 4 hψ3)))
      have hψjd : ((shortCurve a b).ψ (((q * d : ℕ)) : ℤ)).evalEval x0 y0 = 0 := by
        apply (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mpr
        have e : (((q * d : ℕ)) : ℤ) = (q : ℤ) * (d : ℤ) := by push_cast; ring
        rw [e, mul_zsmul, hdP, smul_zero]
      have hψ2 : ((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0 ≠ 0 := by
        rw [shortCurve_ψ₂_evalEval]
        exact h2y
      have hψ4 : ((shortCurve a b).ψ (4 : ℤ)).evalEval x0 y0 ≠ 0 := by
        have h := hψof 4 ⟨0, 4, by ring, by omega, by omega⟩
        simpa using h
      have hξ : (Bk a b x0 y0 3 - Bk a b x0 y0 (q * d - 1)).fst ≠ 0 := by
        have hf3 : (Bk a b x0 y0 3).fst =
            x0 - ((shortCurve a b).ψ (4 : ℤ)).evalEval x0 y0 * (2 * y0) *
              ((((shortCurve a b).ψ (3 : ℤ)).evalEval x0 y0) ^ 2)⁻¹ := by
          have h := Bk_fst heq h2y (k := 3) (by simpa using hψ3)
          have e400 : ((3 : ℕ) : ℤ) + 1 = 4 := by norm_num
          have e2' : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
          have e3' : ((3 : ℕ) : ℤ) = 3 := by norm_num
          rw [e400, e2', e3'] at h
          have e2 : ((shortCurve a b).ψ (2 : ℤ)).evalEval x0 y0 = 2 * y0 :=
            shortCurve_ψ₂_evalEval a b x0 y0
          rw [e2] at h
          exact h
        have hfj : (Bk a b x0 y0 (q * d - 1)).fst = x0 := by
          have h := Bk_fst heq h2y (k := q * d - 1) hψqm1
          have e1 : (((q * d - 1 : ℕ)) : ℤ) + 1 = (((q * d : ℕ)) : ℤ) := by
            rw [Nat.cast_sub (Nat.mul_pos hq1 (by omega))]
            norm_num
          rw [h, e1, hψjd]
          simp
        rw [TrivSqZeroExt.fst_sub, hf3, hfj, sub_sub_cancel_left]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hψ4 h2y)
          (inv_ne_zero (pow_ne_zero 2 hψ3)))
      have ha' : Bk a b x0 y0 (q * d - 1 + 3) =
          ((Zk a b x0 y0 3 - Zk a b x0 y0 (q * d - 1)) *
            (Bk a b x0 y0 3 - Bk a b x0 y0 (q * d - 1))⁻¹) ^ 2 -
            Bk a b x0 y0 (q * d - 1) - Bk a b x0 y0 3 := by
        have e : q * d - 1 + 3 = q * d + 2 := by omega
        rw [e]
        exact hb2 q hq1
      have hb' : Zk a b x0 y0 (q * d - 1 + 3) =
          ((Zk a b x0 y0 3 - Zk a b x0 y0 (q * d - 1)) *
            (Bk a b x0 y0 3 - Bk a b x0 y0 (q * d - 1))⁻¹) *
            (Bk a b x0 y0 (q * d - 1) - Bk a b x0 y0 (q * d - 1 + 3)) -
            Zk a b x0 y0 (q * d - 1) := by
        have e : q * d - 1 + 3 = q * d + 2 := by omega
        rw [e]
        exact hb2y q hq1
      have hres := bridge2_step heq h2y h2ne hcurve_m hD_m hcurve_3 hD_3' hξ hηm hη3 ha' hb'
      rw [show q * d - 1 + 3 = q * d + 2 from by omega] at hres
      rw [hmeq]
      refine ⟨hres, ?_⟩
      rintro (h | h)
      · omega
      · have e : (q * d + 2) % d = 2 := by rw [← hmeq, hmod, hr2]
        rw [e] at h
        omega
    · -- r ≥ 3: standard step (bootstrap when r = 3 and q ≥ 1)
      have hr3 : 3 ≤ r := by omega
      have hmlt : m - 1 < m := by omega
      have hdvd_m1 : ¬ (d ∣ m - 1) := by
        intro hdvd
        have h1 : d ∣ q * d := ⟨q, mul_comm q d⟩
        have e : m - 1 = q * d + (r - 1) := by omega
        rw [e] at hdvd
        have h2 : d ∣ r - 1 := by
          have h := Nat.dvd_sub hdvd h1
          have e2 : q * d + (r - 1) - q * d = r - 1 := by omega
          rwa [e2] at h
        exact absurd h2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hIHm1 := ih (m - 1) hmlt (by omega) (by omega) hdvd_m1
      obtain ⟨⟨hcurve_m1, hD_m1⟩, hprod_m1⟩ := hIHm1
      have hψm2 : ((shortCurve a b).ψ (((m - 2 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 :=
        hψof _ ⟨q, r - 2, by omega, by omega, by omega⟩
      have hψm1nat : ((shortCurve a b).ψ (((m - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 :=
        hψnat _ hdvd_m1
      have hψ2m1 : ((shortCurve a b).ψ (2 * (((m - 1 : ℕ)) : ℤ))).evalEval x0 y0 ≠ 0 := by
        have h := hψnat (2 * (m - 1)) (hdvd2 _ hdvd_m1)
        have e : (((2 * (m - 1) : ℕ)) : ℤ) = 2 * (((m - 1 : ℕ)) : ℤ) := by push_cast; ring
        rwa [e] at h
      have hψm1' : ((shortCurve a b).ψ ((((m - 1 : ℕ)) : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
        have e : (((m - 1 : ℕ)) : ℤ) - 1 = (((m - 2 : ℕ)) : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
          norm_num
          ring
        rw [e]
        exact hψm2
      have hψp1' : ((shortCurve a b).ψ ((((m - 1 : ℕ)) : ℤ) + 1)).evalEval x0 y0 ≠ 0 := by
        have e : (((m - 1 : ℕ)) : ℤ) + 1 = ((m : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]
          norm_num
        rw [e]
        exact hψm
      have e1 : m - 1 + 1 = m := by omega
      by_cases hboot : r = 3 ∧ 1 ≤ q
      · obtain ⟨hr3eq, hq1⟩ := hboot
        have hlam := hlamM (m - 1) (by omega) hψm1' hψm1nat hψp1' hcurve_m1
        obtain ⟨hres_curve, hres_prod⟩ := step_via_lamM heq h2y h2ne (k := m - 1)
          (by omega) hψm1' hψm1nat hψp1' hψ2m1 hcurve_m1 hD_m1 hlam
        rw [e1] at hres_curve hres_prod
        exact ⟨hres_curve, fun _ => hres_prod⟩
      · have hprod : ProdBk a b x0 y0 (m - 1) := by
          apply hprod_m1
          by_cases hq0 : q = 0
          · by_cases hr3' : r = 3
            · left
              rw [hq0] at hmr
              simp at hmr
              omega
            · right
              have e : (m - 1) % d = r - 1 := by
                have em1 : m - 1 = q * d + (r - 1) := by omega
                rw [em1, Nat.add_comm (q * d) (r - 1), Nat.mul_comm q d,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
          · by_cases hr3' : r = 3
            · exact absurd ⟨hr3', by omega⟩ hboot
            · right
              have e : (m - 1) % d = r - 1 := by
                have em1 : m - 1 = q * d + (r - 1) := by omega
                rw [em1, Nat.add_comm (q * d) (r - 1), Nat.mul_comm q d,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
        obtain ⟨hres_curve, hres_prod⟩ := step_std heq h2y h2ne (k := m - 1)
          (by omega) hψm1' hψm1nat hψp1' hψ2m1 hcurve_m1 hD_m1 hprod
        rw [e1] at hres_curve hres_prod
        exact ⟨hres_curve, fun _ => hres_prod⟩
end XStep

section CardEllPow

variable {K : Type*} [Field K] [IsAlgClosed K] {a b x0 : K} {ell k : ℕ}

set_option maxHeartbeats 3200000 in
/-- Transfer: at a root of `preΨ_{ℓ^k}` whose point has exact order `d = ℓ^s < ℓ^k`
    (or `= ℓ^k`), the derivative is nonzero. -/
lemma preΨ_pow_deriv_ne_zero (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hk : 1 ≤ k)
    (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hb1 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 2)
    (hb1y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 1)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hb2 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 3)
    (hb2y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 2)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hlamM : ∀ (xx y0 : K) (kk : ℕ), 2 ≤ kk →
      ((shortCurve a b).ψ ((kk : ℤ) - 1)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ (kk : ℤ)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ ((kk : ℤ) + 1)).evalEval xx y0 ≠ 0 →
      (Zk a b xx y0 kk) ^ 2 =
        (Bk a b xx y0 kk) ^ 3 + inl a * (Bk a b xx y0 kk) + inl b →
      ((-yS a xx y0 - Zk a b xx y0 kk) * (xS xx - Bk a b xx y0 kk)⁻¹) ^ 2 -
        Bk a b xx y0 kk - xS xx = Bk a b xx y0 (kk - 1))
    (hx0 : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).eval x0 = 0) :
    ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative.eval x0 ≠ 0 := by
  have hellodd : Odd ell := hellprime.odd_of_ne_two (by omega)
  have hoddpow : Odd (ell ^ k) := hellodd.pow
  obtain ⟨t, ht⟩ := hellodd.pow
  set y0 : K := shortY0 a b x0 with hy0def
  have heq : y0 ^ 2 = x0 ^ 3 + a * x0 + b := shortY0_sq x0
  have hΨ2ne : ((shortCurve a b).Ψ₂Sq).eval x0 ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (((ell ^ k : ℕ)) : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx0
  have hy0ne : y0 ≠ 0 := by
    intro hz
    apply hΨ2ne
    rw [shortCurve_Ψ₂Sq_eval, ← heq, hz]
    simp
  have h2y : (2 : K) * y0 ≠ 0 := mul_ne_zero h2 hy0ne
  have hns : (shortCurve a b).toAffine.Nonsingular x0 y0 :=
    short_nonsingular_of_sq_eq hΔ heq
  have hψn : ((shortCurve a b).ψ (((ell ^ k : ℕ)) : ℤ)).evalEval x0 y0 = 0 := by
    rw [short_ψ_evalEval a b heq, if_neg (odd_cast_ne_even_of_odd hoddpow), hx0]
    simp
  have hnP0 : (((ell ^ k : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 :=
    (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψn
  have hP0ne : shortP a b x0 y0 hns ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero hns
  set d0 : ℕ := addOrderOf (shortP a b x0 y0 hns) with hd0def
  have hord : addOrderOf (shortP a b x0 y0 hns) = d0 := rfl
  have hd0dvd : d0 ∣ ell ^ k := by
    have h1 : (ell ^ k : ℕ) • shortP a b x0 y0 hns = 0 := by exact_mod_cast hnP0
    exact addOrderOf_dvd_of_nsmul_eq_zero h1
  have hd01 : d0 ≠ 1 := by
    intro h1
    apply hP0ne
    have h2 : d0 • shortP a b x0 y0 hns = 0 := addOrderOf_nsmul_eq_zero _
    rw [h1] at h2
    simpa using h2
  obtain ⟨s, hsle, hseq⟩ := (Nat.dvd_prime_pow hellprime).mp hd0dvd
  have hs1 : 1 ≤ s := by
    by_contra hc
    push_neg at hc
    interval_cases s
    simp at hseq
    exact hd01 hseq
  have hd05 : 5 ≤ d0 := by
    have hle : ell ^ 1 ≤ ell ^ s := Nat.pow_le_pow_right (by omega) hs1
    rw [pow_one] at hle
    omega
  have hdodd0 : Odd d0 := by
    have h : Odd (ell ^ s) := hellodd.pow
    rwa [← hseq] at h
  have hψne : ∀ j : ℤ, ¬((d0 : ℤ) ∣ j) →
      ((shortCurve a b).ψ j).evalEval x0 y0 ≠ 0 := by
    intro j hj hψ0
    apply hj
    have hjP : j • shortP a b x0 y0 hns = 0 :=
      (ψ_eq_zero_iff_zsmul_eq_zero a b hns h2y).mp hψ0
    have hz : (j.natAbs) • shortP a b x0 y0 hns = 0 := by
      rcases le_total (0 : ℤ) j with hj0 | hj0
      · have e : (((j.natAbs : ℕ)) : ℤ) = j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e]; exact hjP
        exact_mod_cast h2
      · have e : (((j.natAbs : ℕ)) : ℤ) = -j := by omega
        have h2 : (((j.natAbs : ℕ)) : ℤ) • shortP a b x0 y0 hns = 0 := by
          rw [e, neg_zsmul, hjP, neg_zero]
        exact_mod_cast h2
    have hdvd : d0 ∣ j.natAbs := addOrderOf_dvd_of_nsmul_eq_zero hz
    have hdvdZ : ((d0 : ℤ)) ∣ ((j.natAbs : ℤ)) := by exact_mod_cast hdvd
    rw [Int.natCast_natAbs] at hdvdZ
    rcases abs_choice j with h' | h' <;> rw [h'] at hdvdZ
    · exact hdvdZ
    · exact dvd_neg.mp hdvdZ
  -- invariant at `ell^k - 1` from the bridged induction
  have hn5 : 5 ≤ ell ^ k := by
    calc (5 : ℕ) ≤ ell := hell5
      _ = ell ^ 1 := by rw [pow_one]
      _ ≤ ell ^ k := Nat.pow_le_pow_right (by omega) hk
  have hndvd : ¬ (d0 ∣ ell ^ k - 1) := by
    intro hd
    have h := Nat.dvd_sub hd0dvd hd
    have e : ell ^ k - (ell ^ k - 1) = 1 := by
      have : 1 ≤ ell ^ k := by omega
      omega
    rw [e] at h
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hTall := curveInv_all (a := a) (b := b) (x0 := x0) (y0 := y0) heq h2y h2
    (d := d0) (B := ell ^ k - 1) hd05 hdodd0 hns hord hψne
    (fun j hj => hb1 x0 d0 j hj) (fun j hj => hb1y x0 d0 j hj)
    (fun j hj => hb2 x0 d0 j hj) (fun j hj => hb2y x0 d0 j hj)
    (fun kk hkk h1 h2' h3 hc => hlamM x0 y0 kk hkk h1 h2' h3 hc)
    (ell ^ k - 1) (by omega) (le_refl _) hndvd
  obtain ⟨-, hTminv⟩ := hTall.1
  -- `fst (Zk (ell^k-1)) = -y0` via periodicity
  have hψnm1ne : ((shortCurve a b).ψ (((ell ^ k - 1 : ℕ)) : ℤ)).evalEval x0 y0 ≠ 0 := by
    apply hψne
    intro hd
    have hd' : d0 ∣ ell ^ k - 1 := by exact_mod_cast hd
    exact hndvd hd'
  have hfstZ : (Zk a b x0 y0 (ell ^ k - 1)).fst = -y0 := by
    have hper := psi_two_mul_sub_two heq h2y (by omega : 3 ≤ d0) hdodd0 hns hord
      hψne (n := ell ^ k) (Nat.pow_pos (by omega : 0 < ell)) hd0dvd
    have ecast : (((ell ^ k - 1 : ℕ)) : ℤ) = ((ell ^ k : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell ^ k)]
      norm_num
    rw [Zk_fst]
    have e2k : (2 : ℤ) * (((ell ^ k - 1 : ℕ)) : ℤ) = 2 * ((ell ^ k : ℕ) : ℤ) - 2 := by
      rw [ecast]; ring
    rw [e2k, ecast, hper]
    have hψnm1ne' : ((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0 ≠ 0 := by
      rw [← ecast]
      exact hψnm1ne
    have hne : (2 : K) * (((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0) ^ 4 ≠ 0 :=
      mul_ne_zero h2 (pow_ne_zero 4 hψnm1ne')
    calc -2 * y0 * (((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0) ^ 4 *
          (2 * (((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0) ^ 4)⁻¹
        = (-y0) * ((2 * (((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0) ^ 4) *
            (2 * (((shortCurve a b).ψ (((ell ^ k : ℕ) : ℤ) - 1)).evalEval x0 y0) ^ 4)⁻¹) := by ring
      _ = -y0 := by rw [mul_inv_cancel₀ hne]; ring
  -- polynomial side: `snd (Bk (ell^k - 1))`
  have hsndBk := snd_Bk_sub_one (a := a) (b := b) (x0 := x0) (y0 := y0) heq h2y
    hoddpow (by omega) hψnm1ne hx0
  have hinv_eq : (Bk a b x0 y0 (ell ^ k - 1)).snd * y0 =
      ((ell ^ k - 1 : ℕ) : K) * (-y0) := by
    rw [hfstZ] at hTminv
    exact hTminv
  rw [hsndBk] at hinv_eq
  have hellK : (((ell ^ k - 1 : ℕ)) : K) = ((ell : ℤ) : K) ^ k - 1 := by
    have e1 : (((ell ^ k - 1 : ℕ)) : K) = ((ell ^ k : ℕ) : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ell ^ k)]
      norm_num
    rw [e1]
    simp
  rw [hellK] at hinv_eq
  have hX : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative.eval x0 *
        ((shortCurve a b).preΨ (((ell ^ k - 2 : ℕ)) : ℤ)).eval x0 *
        (((shortCurve a b).ΨSq (((ell ^ k - 1 : ℕ)) : ℤ)).eval x0)⁻¹ =
      ((ell : ℤ) : K) ^ k := by
    have h1 : (1 - ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative.eval x0 *
          ((shortCurve a b).preΨ (((ell ^ k - 2 : ℕ)) : ℤ)).eval x0 *
          (((shortCurve a b).ΨSq (((ell ^ k - 1 : ℕ)) : ℤ)).eval x0)⁻¹) =
        -(((ell : ℤ) : K) ^ k - 1) := by
      apply mul_left_cancel₀ hy0ne
      linear_combination hinv_eq
    linear_combination -h1
  intro hD0
  rw [hD0] at hX
  simp only [zero_mul, mul_zero] at hX
  have hne : ((ell : ℤ) : K) ^ k ≠ 0 := pow_ne_zero k hell0
  exact hne (by linear_combination -hX)

lemma preΨ_pow_separable_short (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hk : 1 ≤ k)
    (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hb1 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 2)
    (hb1y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 1)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hb2 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 3)
    (hb2y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 2)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hlamM : ∀ (xx y0 : K) (kk : ℕ), 2 ≤ kk →
      ((shortCurve a b).ψ ((kk : ℤ) - 1)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ (kk : ℤ)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ ((kk : ℤ) + 1)).evalEval xx y0 ≠ 0 →
      (Zk a b xx y0 kk) ^ 2 =
        (Bk a b xx y0 kk) ^ 3 + inl a * (Bk a b xx y0 kk) + inl b →
      ((-yS a xx y0 - Zk a b xx y0 kk) * (xS xx - Bk a b xx y0 kk)⁻¹) ^ 2 -
        Bk a b xx y0 kk - xS xx = Bk a b xx y0 (kk - 1)) :
    ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).Separable := by
  classical
  have hell0k : (((ell ^ k : ℕ) : ℤ) : K) ≠ 0 := by
    exact_mod_cast pow_ne_zero k hell0
  have hn5 : 5 ≤ ell ^ k := by
    calc (5 : ℕ) ≤ ell := hell5
      _ = ell ^ 1 := by rw [pow_one]
      _ ≤ ell ^ k := Nat.pow_le_pow_right (by omega) hk
  have hp0 : (shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ) ≠ 0 :=
    (shortCurve a b).preΨ_ne_zero hell0k
  have hsplits : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).Splits := by
    have h := IsAlgClosed.splits_codomain (f := RingHom.id K)
      (p := (shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ))
    simpa using h
  have hderiv_ne : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative ≠ 0 := by
    intro hd0
    have hpos : 0 < ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).natDegree :=
      (shortCurve a b).natDegree_preΨ_pos (by
        simp [Int.natAbs_natCast]
        omega) hell0k
    have hcard : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).roots.card =
        ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).natDegree :=
      (hsplits.natDegree_eq_card_roots).symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (s :=
      ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).roots) (by
        intro hr
        rw [hr, Multiset.card_zero] at hcard
        omega)
    have hx0 : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).eval x = 0 :=
      (mem_roots hp0).mp hx
    have hdz := preΨ_pow_deriv_ne_zero (a := a) (b := b) (x0 := x) h2 hell5 hellprime hk
      hell0 hΔ hb1 hb1y hb2 hb2y hlamM hx0
    apply hdz
    rw [hd0]
    simp
  have hnodup : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_cases hx0 : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).eval x = 0
    · have hle := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
        ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)) x hderiv_ne
      have hd0 : ((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative.rootMultiplicity x = 0 :=
        rootMultiplicity_eq_zero (by
          show ¬((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).derivative.IsRoot x
          exact preΨ_pow_deriv_ne_zero (a := a) (b := b) (x0 := x) h2 hell5 hellprime hk
            hell0 hΔ hb1 hb1y hb2 hb2y hlamM hx0)
      omega
    · rw [rootMultiplicity_eq_zero
        (show ¬((shortCurve a b).preΨ (((ell ^ k : ℕ)) : ℤ)).IsRoot x from hx0)]
      exact Nat.zero_le 1
  exact (Polynomial.nodup_roots_iff_of_splits hp0 hsplits).mp hnodup

lemma short_nsmul_eq_zero_of_preΨ_eval_eq_zero_gen (h2 : (2 : K) ≠ 0) {nn : ℕ}
    (hnodd : Odd nn) (hΔ : (shortCurve a b).Δ ≠ 0)
    [(shortCurve a b).IsElliptic] {x eps : K}
    (heps : eps ^ 2 = x ^ 3 + a * x + b)
    (hx : ((shortCurve a b).preΨ (nn : ℤ)).eval x = 0)
    (h : (shortCurve a b).toAffine.Nonsingular x eps) :
    (nn : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
  obtain ⟨t, ht⟩ := (show ∃ t, nn = 2 * t + 1 from hnodd)
  have hΨ2 : ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (nn : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx
  rw [shortCurve_Ψ₂Sq_eval] at hΨ2
  have hepsne : eps ≠ 0 := by
    intro hz
    apply hΨ2
    rw [hz] at heps
    simp [← heps]
  have h2eps : (2 : K) * eps ≠ 0 := mul_ne_zero h2 hepsne
  have hψ : ((shortCurve a b).ψ (nn : ℤ)).evalEval x eps = 0 := by
    rw [short_ψ_evalEval a b heps, if_neg (odd_cast_ne_even_of_odd hnodd), hx]
    simp
  have hz := (ψ_eq_zero_iff_zsmul_eq_zero a b h h2eps).mp hψ
  exact_mod_cast hz

lemma short_preΨ_eval_eq_zero_of_mem_roots_gen {nn : ℕ}
    (hn0 : (((nn : ℤ)) : K) ≠ 0) {x : K}
    (hx : x ∈ ((shortCurve a b).preΨ (nn : ℤ)).roots.toFinset) :
    ((shortCurve a b).preΨ (nn : ℤ)).eval x = 0 := by
  have hne : (shortCurve a b).preΨ (nn : ℤ) ≠ 0 :=
    (shortCurve a b).preΨ_ne_zero hn0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne] at hx
  exact hx

lemma short_preΨ_roots_card_of_separable (h2 : (2 : K) ≠ 0) {nn : ℕ}
    (hnodd : Odd nn) (hn0 : (((nn : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hsep : ((shortCurve a b).preΨ (nn : ℤ)).Separable) :
    (((shortCurve a b).preΨ (nn : ℤ)).roots.toFinset).card = (nn ^ 2 - 1) / 2 := by
  have hsplits : ((shortCurve a b).preΨ (nn : ℤ)).Splits := by
    have h := IsAlgClosed.splits_codomain (f := RingHom.id K)
      (p := (shortCurve a b).preΨ (nn : ℤ))
    simpa using h
  have hcard : ((shortCurve a b).preΨ (nn : ℤ)).roots.card =
      ((shortCurve a b).preΨ (nn : ℤ)).natDegree :=
    hsplits.natDegree_eq_card_roots.symm
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard,
    (shortCurve a b).natDegree_preΨ hn0]
  simp [Int.natAbs_natCast, odd_cast_ne_even_of_odd hnodd]

lemma shortY0_ne_zero_preΨ_gen (h2 : (2 : K) ≠ 0) {nn : ℕ} (hnodd : Odd nn)
    (hΔ : (shortCurve a b).Δ ≠ 0) {x : K}
    (hx : ((shortCurve a b).preΨ (nn : ℤ)).eval x = 0) : shortY0 a b x ≠ 0 := by
  obtain ⟨t, ht⟩ := (show ∃ t, nn = 2 * t + 1 from hnodd)
  have hΨ2 : ((shortCurve a b).Ψ₂Sq).eval x ≠ 0 := by
    apply short_Ψ₂Sq_eval_ne_zero_of_preΨ_odd_eval_eq_zero h2 hΔ (k := t)
    have e : (2 * ((t : ℤ)) + 1) = (nn : ℤ) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact hx
  intro hz
  rw [shortCurve_Ψ₂Sq_eval, ← shortY0_sq, hz] at hΨ2
  simp at hΨ2

noncomputable def nTorsionRevGen (h2 : (2 : K) ≠ 0) {nn : ℕ}
    (hnodd : Odd nn) (hn0 : (((nn : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0) [(shortCurve a b).IsElliptic] :
    Option (Σ s : {x // x ∈ ((shortCurve a b).preΨ (nn : ℤ)).roots.toFinset}, Bool) →
      {P : (shortCurve a b).toAffine.Point // (nn : ℕ) • P = 0} :=
  fun Q => match Q with
  | none => ⟨0, by simp⟩
  | some ⟨s, bf⟩ =>
    ⟨WeierstrassCurve.Affine.Point.some (x := s.1)
        (y := if bf then shortY0 a b s.1 else -shortY0 a b s.1) (by
      apply short_nonsingular_of_sq_eq hΔ
      by_cases hb : bf = true <;> simp [hb, shortY0_sq]), by
      have hs0 : ((shortCurve a b).preΨ (nn : ℤ)).eval s.1 = 0 :=
        short_preΨ_eval_eq_zero_of_mem_roots_gen hn0 s.2
      have heps : (if bf then shortY0 a b s.1 else -shortY0 a b s.1) ^ 2
          = s.1 ^ 3 + a * s.1 + b := by
        by_cases hb : bf = true <;> simp [hb, shortY0_sq]
      exact short_nsmul_eq_zero_of_preΨ_eval_eq_zero_gen h2 hnodd hΔ heps hs0 _⟩

theorem card_torsion_short_of_separable (h2 : (2 : K) ≠ 0) {nn : ℕ}
    (hnodd : Odd nn) (hn0 : (((nn : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hsep : ((shortCurve a b).preΨ (nn : ℤ)).Separable) :
    Nat.card {P : (shortCurve a b).toAffine.Point // (nn : ℕ) • P = 0} = nn ^ 2 := by
  classical
  obtain ⟨t, ht⟩ := (show ∃ t, nn = 2 * t + 1 from hnodd)
  haveI : (shortCurve a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hbij : Function.Bijective (nTorsionRevGen h2 hnodd hn0 hΔ) := by
    constructor
    · intro Q₁ Q₂ hab
      cases Q₁ with
      | none =>
        cases Q₂ with
        | none => rfl
        | some Q =>
          obtain ⟨s, bf⟩ := Q
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv.symm
      | some Q₁ =>
        cases Q₂ with
        | none =>
          obtain ⟨s, bf⟩ := Q₁
          exfalso
          have hv := congrArg Subtype.val hab
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hv
        | some Q₂ =>
          obtain ⟨s1, bf1⟩ := Q₁
          obtain ⟨s2, bf2⟩ := Q₂
          have hv := congrArg Subtype.val hab
          simp only [nTorsionRevGen, WeierstrassCurve.Affine.Point.some.injEq] at hv
          obtain ⟨hx, hy⟩ := hv
          have hs : s1 = s2 := Subtype.ext hx
          subst hs
          have hYne : shortY0 a b s1.1 ≠ 0 :=
            shortY0_ne_zero_preΨ_gen h2 hnodd hΔ
              (short_preΨ_eval_eq_zero_of_mem_roots_gen hn0 s1.2)
          have hbf : bf1 = bf2 := by
            cases bf1 <;> cases bf2
            · rfl
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination -hy)).resolve_left h2)
            · exfalso
              simp at hy
              exact hYne ((mul_eq_zero.mp (show (2 : K) * shortY0 a b s1.1 = 0 by
                linear_combination hy)).resolve_left h2)
            · rfl
          rw [hbf]
    · rintro ⟨P, hP⟩
      cases P with
      | zero => exact ⟨none, Subtype.ext rfl⟩
      | some h =>
        rename_i x y
        have heq : y ^ 2 = x ^ 3 + a * x + b := by
          have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
          simpa [shortCurve] using h1
        have h2y : (2 : K) * y ≠ 0 := by
          intro hz
          have hy0 : y = 0 := (mul_eq_zero.mp hz).resolve_left h2
          have hneg : WeierstrassCurve.Affine.Point.some h
              = -WeierstrassCurve.Affine.Point.some h := by
            rw [WeierstrassCurve.Affine.Point.neg_some]
            simp only [WeierstrassCurve.Affine.Point.some.injEq,
              WeierstrassCurve.Affine.negY]
            refine ⟨trivial, ?_⟩
            simp [shortCurve, hy0]
          have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some h = 0 := by
            rw [two_nsmul]
            nth_rewrite 1 [hneg]
            simp
          have hnnP : (nn : ℕ) • WeierstrassCurve.Affine.Point.some h =
              WeierstrassCurve.Affine.Point.some h := by
            rw [ht, add_nsmul, mul_nsmul, h2P, smul_zero, zero_add, one_nsmul]
          rw [hnnP] at hP
          exact WeierstrassCurve.Affine.Point.some_ne_zero h hP
        have hPz : (nn : ℤ) • shortP a b x y h = 0 := by exact_mod_cast hP
        have hψ : ((shortCurve a b).ψ (nn : ℤ)).evalEval x y = 0 :=
          (ψ_eq_zero_iff_zsmul_eq_zero a b h h2y).mpr hPz
        rw [short_ψ_evalEval a b heq, if_neg (odd_cast_ne_even_of_odd hnodd)] at hψ
        simp only [mul_one] at hψ
        have hmem : x ∈ ((shortCurve a b).preΨ (nn : ℤ)).roots.toFinset := by
          rw [Multiset.mem_toFinset,
            Polynomial.mem_roots ((shortCurve a b).preΨ_ne_zero hn0)]
          exact hψ
        have hsq : (shortY0 a b x) ^ 2 = y ^ 2 := by rw [shortY0_sq, heq]
        rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with hY | hY
        · refine ⟨some ⟨⟨x, hmem⟩, true⟩, ?_⟩
          apply Subtype.ext
          simp only [nTorsionRevGen, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
        · refine ⟨some ⟨⟨x, hmem⟩, false⟩, ?_⟩
          apply Subtype.ext
          simp only [nTorsionRevGen, WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨trivial, by simp [hY]⟩
  rw [Nat.card_congr (Equiv.ofBijective (nTorsionRevGen h2 hnodd hn0 hΔ) hbij).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_bool, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, short_preΨ_roots_card_of_separable h2 hnodd hn0 hΔ hsep]
  rw [ht]
  have e1 : (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by ring
  have e2 : (((2 * t + 1) ^ 2 - 1) / 2) = 2 * t ^ 2 + 2 * t := by
    rw [e1]
    omega
  rw [e2, e1]
  ring

theorem card_ell_pow_torsion_short (h2 : (2 : K) ≠ 0) (hell5 : 5 ≤ ell)
    (hellprime : ell.Prime) (hk : 1 ≤ k)
    (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (hΔ : (shortCurve a b).Δ ≠ 0)
    (hb1 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 2)
    (hb1y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 1) =
        ((Zk a b xx (shortY0 a b xx) 2 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 2 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 1)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hb2 : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Bk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) 3)
    (hb2y : ∀ (xx : K) (dd j : ℕ), 1 ≤ j →
      Zk a b xx (shortY0 a b xx) (j * dd + 2) =
        ((Zk a b xx (shortY0 a b xx) 3 - Zk a b xx (shortY0 a b xx) (j * dd - 1)) *
          (Bk a b xx (shortY0 a b xx) 3 - Bk a b xx (shortY0 a b xx) (j * dd - 1))⁻¹) *
          (Bk a b xx (shortY0 a b xx) (j * dd - 1) - Bk a b xx (shortY0 a b xx) (j * dd + 2)) -
          Zk a b xx (shortY0 a b xx) (j * dd - 1))
    (hlamM : ∀ (xx y0 : K) (kk : ℕ), 2 ≤ kk →
      ((shortCurve a b).ψ ((kk : ℤ) - 1)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ (kk : ℤ)).evalEval xx y0 ≠ 0 →
      ((shortCurve a b).ψ ((kk : ℤ) + 1)).evalEval xx y0 ≠ 0 →
      (Zk a b xx y0 kk) ^ 2 =
        (Bk a b xx y0 kk) ^ 3 + inl a * (Bk a b xx y0 kk) + inl b →
      ((-yS a xx y0 - Zk a b xx y0 kk) * (xS xx - Bk a b xx y0 kk)⁻¹) ^ 2 -
        Bk a b xx y0 kk - xS xx = Bk a b xx y0 (kk - 1)) :
    Nat.card {P : (shortCurve a b).toAffine.Point // (ell ^ k : ℕ) • P = 0} = ell ^ (2 * k) := by
  have hoddpow : Odd (ell ^ k) := (hellprime.odd_of_ne_two (by omega)).pow
  have hn0k : (((ell ^ k : ℕ) : ℤ) : K) ≠ 0 := by
    exact_mod_cast pow_ne_zero k hell0
  have hsep := preΨ_pow_separable_short h2 hell5 hellprime hk hell0 hΔ
    hb1 hb1y hb2 hb2y hlamM
  have h := card_torsion_short_of_separable h2 hoddpow hn0k hΔ hsep
  rwa [← pow_mul, mul_comm k 2] at h

theorem card_ell_pow_torsion [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hell5 : 5 ≤ ell) (hellprime : ell.Prime) (hk : 1 ≤ k)
    (hell0 : (((ell : ℤ)) : K) ≠ 0)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hb1 : ∀ (aa bb xx : K) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Bk aa bb xx (shortY0 aa bb xx) (j * dd + 1) =
        ((Zk aa bb xx (shortY0 aa bb xx) 2 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 2 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) 2))
    (hb1y : ∀ (aa bb xx : K) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Zk aa bb xx (shortY0 aa bb xx) (j * dd + 1) =
        ((Zk aa bb xx (shortY0 aa bb xx) 2 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 2 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) *
          (Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) (j * dd + 1)) -
          Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)))
    (hb2 : ∀ (aa bb xx : K) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Bk aa bb xx (shortY0 aa bb xx) (j * dd + 2) =
        ((Zk aa bb xx (shortY0 aa bb xx) 3 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 3 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) 3))
    (hb2y : ∀ (aa bb xx : K) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Zk aa bb xx (shortY0 aa bb xx) (j * dd + 2) =
        ((Zk aa bb xx (shortY0 aa bb xx) 3 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 3 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) *
          (Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) (j * dd + 2)) -
          Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)))
    (hlamM : ∀ (aa bb xx y0 : K) (kk : ℕ), 2 ≤ kk →
      ((shortCurve aa bb).ψ ((kk : ℤ) - 1)).evalEval xx y0 ≠ 0 →
      ((shortCurve aa bb).ψ (kk : ℤ)).evalEval xx y0 ≠ 0 →
      ((shortCurve aa bb).ψ ((kk : ℤ) + 1)).evalEval xx y0 ≠ 0 →
      (Zk aa bb xx y0 kk) ^ 2 =
        (Bk aa bb xx y0 kk) ^ 3 + inl aa * (Bk aa bb xx y0 kk) + inl bb →
      ((-yS aa xx y0 - Zk aa bb xx y0 kk) * (xS xx - Bk aa bb xx y0 kk)⁻¹) ^ 2 -
        Bk aa bb xx y0 kk - xS xx = Bk aa bb xx y0 (kk - 1)) :
    Nat.card {P : W.toAffine.Point // (ell ^ k : ℕ) • P = 0} = ell ^ (2 * k) := by
  classical
  haveI : Invertible (2 : K) := invertibleOfNonzero h2
  haveI : Invertible (3 : K) := invertibleOfNonzero h3
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_isShortNF W
  haveI : (C • W).IsShortNF := hC
  have hEq : C • W = shortCurve (C • W).a₄ (C • W).a₆ := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨WeierstrassCurve.IsShortNF.a₁, WeierstrassCurve.IsShortNF.a₂,
      WeierstrassCurve.IsShortNF.a₃, rfl, rfl⟩
  have hΔ : (shortCurve (C • W).a₄ (C • W).a₆).Δ ≠ 0 := by
    rw [← hEq]
    exact (inferInstance : (C • W).IsElliptic).isUnit.ne_zero
  have e := variableChangePointAddEquiv W C
  have e2 : {P : (C • W).toAffine.Point // (ell ^ k : ℕ) • P = 0}
      ≃ {P : W.toAffine.Point // (ell ^ k : ℕ) • P = 0} :=
    { toFun := fun ⟨P, hP⟩ => ⟨e P, by rw [← map_nsmul, hP, map_zero]⟩
      invFun := fun ⟨P, hP⟩ => ⟨e.symm P, by
        apply e.injective
        rw [map_nsmul, AddEquiv.apply_symm_apply, hP, map_zero]⟩
      left_inv := fun ⟨P, hP⟩ => by simp
      right_inv := fun ⟨P, hP⟩ => by simp }
  rw [← Nat.card_congr e2, hEq]
  exact card_ell_pow_torsion_short h2 hell5 hellprime hk hell0 hΔ
    (fun xx dd j hj => hb1 (C • W).a₄ (C • W).a₆ xx dd j hj hΔ)
    (fun xx dd j hj => hb1y (C • W).a₄ (C • W).a₆ xx dd j hj hΔ)
    (fun xx dd j hj => hb2 (C • W).a₄ (C • W).a₆ xx dd j hj hΔ)
    (fun xx dd j hj => hb2y (C • W).a₄ (C • W).a₆ xx dd j hj hΔ)
    (fun xx y0 kk hkk h1 h2' h3 hc => hlamM (C • W).a₄ (C • W).a₆ xx y0 kk hkk h1 h2' h3 hc)

theorem card_ell_pow_torsion_baseChange (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hell5 : 5 ≤ ell) (hellprime : ell.Prime) (hk : 1 ≤ k)
    (hpell : p ≠ ell)
    [((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic]
    (hb1 : ∀ (aa bb : AlgebraicClosure (ZMod p)) (xx : AlgebraicClosure (ZMod p)) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Bk aa bb xx (shortY0 aa bb xx) (j * dd + 1) =
        ((Zk aa bb xx (shortY0 aa bb xx) 2 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 2 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) 2))
    (hb1y : ∀ (aa bb xx : AlgebraicClosure (ZMod p)) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Zk aa bb xx (shortY0 aa bb xx) (j * dd + 1) =
        ((Zk aa bb xx (shortY0 aa bb xx) 2 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 2 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) *
          (Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) (j * dd + 1)) -
          Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)))
    (hb2 : ∀ (aa bb xx : AlgebraicClosure (ZMod p)) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Bk aa bb xx (shortY0 aa bb xx) (j * dd + 2) =
        ((Zk aa bb xx (shortY0 aa bb xx) 3 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 3 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) ^ 2 -
          Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) 3))
    (hb2y : ∀ (aa bb xx : AlgebraicClosure (ZMod p)) (dd j : ℕ), 1 ≤ j →
      ((shortCurve aa bb).Δ ≠ 0 →
      Zk aa bb xx (shortY0 aa bb xx) (j * dd + 2) =
        ((Zk aa bb xx (shortY0 aa bb xx) 3 - Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)) *
          (Bk aa bb xx (shortY0 aa bb xx) 3 - Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1))⁻¹) *
          (Bk aa bb xx (shortY0 aa bb xx) (j * dd - 1) - Bk aa bb xx (shortY0 aa bb xx) (j * dd + 2)) -
          Zk aa bb xx (shortY0 aa bb xx) (j * dd - 1)))
    (hlamM : ∀ (aa bb xx y0 : AlgebraicClosure (ZMod p)) (kk : ℕ), 2 ≤ kk →
      ((shortCurve aa bb).ψ ((kk : ℤ) - 1)).evalEval xx y0 ≠ 0 →
      ((shortCurve aa bb).ψ (kk : ℤ)).evalEval xx y0 ≠ 0 →
      ((shortCurve aa bb).ψ ((kk : ℤ) + 1)).evalEval xx y0 ≠ 0 →
      (Zk aa bb xx y0 kk) ^ 2 =
        (Bk aa bb xx y0 kk) ^ 3 + inl aa * (Bk aa bb xx y0 kk) + inl bb →
      ((-yS aa xx y0 - Zk aa bb xx y0 kk) * (xS xx - Bk aa bb xx y0 kk)⁻¹) ^ 2 -
        Bk aa bb xx y0 kk - xS xx = Bk aa bb xx y0 (kk - 1)) :
    Nat.card {P : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.Point // (ell ^ k : ℕ) • P = 0} = ell ^ (2 * k) := by
  have hdvd2 : ¬ p ∣ 2 := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have hdvd3 : ¬ p ∣ 3 := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp hd)
  have hdvdell : ¬ p ∣ ell ^ k := by
    intro hd
    have h := (Fact.out : p.Prime).dvd_of_dvd_pow hd
    exact hpell ((Nat.prime_dvd_prime_iff_eq Fact.out hellprime).mp h)
  have h2K : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 2 hdvd2
    exact_mod_cast h
  have h3K : (3 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p 3 hdvd3
    exact_mod_cast h
  have hell0K : (((ell : ℤ)) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h := natCast_ne_zero_algebraicClosure_zmod p ell (by
      intro hd
      exact hpell ((Nat.prime_dvd_prime_iff_eq Fact.out hellprime).mp hd))
    exact_mod_cast h
  haveI : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).IsElliptic :=
    ⟨(inferInstance : ((M.map (Int.castRingHom (ZMod p))).baseChange
      (AlgebraicClosure (ZMod p))).toAffine.IsElliptic).isUnit⟩
  exact card_ell_pow_torsion h2K h3K hell5 hellprime hk hell0K _
    hb1 hb1y hb2 hb2y hlamM

end CardEllPow

end Imscribing.Millennium.BSDOddTorsion

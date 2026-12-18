module
import Mathlib
import Imscribing.Millennium.ShintaniBarnesLayer3

/-!
# Shintani Layer 3 analytic instantiation: convergent Barnes double zeta

For real `s > 2` and periods `ω = (ω₁, ω₂)`, `w > 0`, this file constructs
the convergent-region Barnes double zeta function and its Mellin formula:

* `barnesDoubleZeta ω s w = ∑' p : ℕ × ℕ, (w + p₁ω₁ + p₂ω₂)^(-s)` is
  absolutely summable, by comparison with the product
  `C·(1+m)^(-s/2)(1+n)^(-s/2)` (`summable_barnesTerm`).
* Each term is a single Mellin integrand:
  `∫₀^∞ t^(s-1) e^(-λt) dt = λ^(-s) Γ(s)`
  (`integral_rpow_mul_exp_neg_mul_Ioi'`), integrable on `Ioi 0` by rescaling
  `Real.GammaIntegral_convergent` (`integrableOn_rpow_mul_exp_neg_mul_Ioi`).
* Summing and using `integral_tsum_of_summable_integral_norm` plus the
  geometric-series factorization of `e^(-λ(p)t)` gives, for `s > 2`:
  `Γ(s)·ζ₂(s;w,ω) = ∫₀^∞ t^(s-1) e^(-wt) /
   ((1-e^(-ω₁t))(1-e^(-ω₂t))) dt`
  (`gamma_mul_barnesDoubleZeta_eq_integral`).

Remaining analytic input for a full `BarnesDoubleZetaModel ω` instance:
analytic continuation of `ζ₂` to `s = 0` (value `B_{2,2}` and Lerch
derivative), which is the Hankel-contour / Hurwitz functional-equation step.
-/

namespace Imscribing.Millennium.Shintani

open Real Set MeasureTheory Filter Topology

variable {ω : PeriodPair}

/-- The Barnes lattice point `λ(p) = w + p₁ω₁ + p₂ω₂`. -/
noncomputable def barnesLambda (w : ℝ) (p : ℕ × ℕ) : ℝ :=
  w + (p.1 : ℝ) * ω.ω₁ + (p.2 : ℝ) * ω.ω₂

theorem barnesLambda_pos {w : ℝ} (hw : 0 < w) (p : ℕ × ℕ) :
    0 < barnesLambda (ω := ω) w p := by
  rw [barnesLambda]
  have h1 : 0 ≤ (p.1 : ℝ) * ω.ω₁ := mul_nonneg (Nat.cast_nonneg _) ω.hω₁.le
  have h2 : 0 ≤ (p.2 : ℝ) * ω.ω₂ := mul_nonneg (Nat.cast_nonneg _) ω.hω₂.le
  linarith

/-- One summand of the Barnes double zeta function (real `s`). -/
noncomputable def barnesTerm (s w : ℝ) (p : ℕ × ℕ) : ℝ :=
  (barnesLambda (ω := ω) w p) ^ (-s)

/-- The Barnes double zeta function in its convergent region `s > 2`. -/
noncomputable def barnesDoubleZeta (s w : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, barnesTerm (ω := ω) s w p

/-- The dominating product sequence for `barnesTerm` when `s > 2`:
`C·(1+m)^(-s/2)·(1+n)^(-s/2)` with `C = (min w ω₁)^(-s/2)(min w ω₂)^(-s/2)`. -/
noncomputable def barnesDominant (s w : ℝ) (p : ℕ × ℕ) : ℝ :=
  (min w ω.ω₁) ^ (-(s / 2)) * (min w ω.ω₂) ^ (-(s / 2)) *
    ((1 + (p.1 : ℝ)) ^ (-(s / 2)) * (1 + (p.2 : ℝ)) ^ (-(s / 2)))

theorem barnesTerm_le_dominant {s w : ℝ} (hw : 0 < w) (hs : 0 < s) (p : ℕ × ℕ) :
    barnesTerm (ω := ω) s w p ≤ barnesDominant (ω := ω) s w p := by
  have hApos : 0 < min w ω.ω₁ := lt_min hw ω.hω₁
  have hBpos : 0 < min w ω.ω₂ := lt_min hw ω.hω₂
  have hlamPos : 0 < barnesLambda (ω := ω) w p := barnesLambda_pos hw p
  have hm1 : (0 : ℝ) ≤ (p.1 : ℝ) * ω.ω₁ := mul_nonneg (Nat.cast_nonneg _) ω.hω₁.le
  have hm2 : (0 : ℝ) ≤ (p.2 : ℝ) * ω.ω₂ := mul_nonneg (Nat.cast_nonneg _) ω.hω₂.le
  have hlamA : min w ω.ω₁ * (1 + (p.1 : ℝ)) ≤ barnesLambda (ω := ω) w p := by
    rw [barnesLambda]
    calc min w ω.ω₁ * (1 + (p.1 : ℝ))
        = min w ω.ω₁ + (p.1 : ℝ) * min w ω.ω₁ := by ring
      _ ≤ w + (p.1 : ℝ) * ω.ω₁ :=
          add_le_add (min_le_left _ _)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
      _ ≤ w + (p.1 : ℝ) * ω.ω₁ + (p.2 : ℝ) * ω.ω₂ := by linarith
  have hlamB : min w ω.ω₂ * (1 + (p.2 : ℝ)) ≤ barnesLambda (ω := ω) w p := by
    rw [barnesLambda]
    calc min w ω.ω₂ * (1 + (p.2 : ℝ))
        = min w ω.ω₂ + (p.2 : ℝ) * min w ω.ω₂ := by ring
      _ ≤ w + (p.2 : ℝ) * ω.ω₂ :=
          add_le_add (min_le_left _ _)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
      _ ≤ w + (p.1 : ℝ) * ω.ω₁ + (p.2 : ℝ) * ω.ω₂ := by linarith
  have hfact : (barnesLambda (ω := ω) w p) ^ (-s)
      = (barnesLambda (ω := ω) w p) ^ (-(s / 2)) *
        (barnesLambda (ω := ω) w p) ^ (-(s / 2)) := by
    rw [← Real.rpow_add hlamPos]
    congr 1
    ring
  have hneg : (-(s / 2) : ℝ) ≤ 0 := by linarith
  have hle1 : (barnesLambda (ω := ω) w p) ^ (-(s / 2))
      ≤ (min w ω.ω₁) ^ (-(s / 2)) * (1 + (p.1 : ℝ)) ^ (-(s / 2)) := by
    calc (barnesLambda (ω := ω) w p) ^ (-(s / 2))
        ≤ (min w ω.ω₁ * (1 + (p.1 : ℝ))) ^ (-(s / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlamA hneg
      _ = (min w ω.ω₁) ^ (-(s / 2)) * (1 + (p.1 : ℝ)) ^ (-(s / 2)) :=
          Real.mul_rpow hApos.le (by positivity)
  have hle2 : (barnesLambda (ω := ω) w p) ^ (-(s / 2))
      ≤ (min w ω.ω₂) ^ (-(s / 2)) * (1 + (p.2 : ℝ)) ^ (-(s / 2)) := by
    calc (barnesLambda (ω := ω) w p) ^ (-(s / 2))
        ≤ (min w ω.ω₂ * (1 + (p.2 : ℝ))) ^ (-(s / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlamB hneg
      _ = (min w ω.ω₂) ^ (-(s / 2)) * (1 + (p.2 : ℝ)) ^ (-(s / 2)) :=
          Real.mul_rpow hBpos.le (by positivity)
  unfold barnesTerm barnesDominant
  rw [hfact]
  calc (barnesLambda (ω := ω) w p) ^ (-(s / 2)) *
        (barnesLambda (ω := ω) w p) ^ (-(s / 2))
      ≤ ((min w ω.ω₁) ^ (-(s / 2)) * (1 + (p.1 : ℝ)) ^ (-(s / 2))) *
        ((min w ω.ω₂) ^ (-(s / 2)) * (1 + (p.2 : ℝ)) ^ (-(s / 2))) :=
        mul_le_mul hle1 hle2 (Real.rpow_nonneg hlamPos.le _)
          (mul_nonneg (Real.rpow_nonneg hApos.le _) (Real.rpow_nonneg (by positivity) _))
    _ = (min w ω.ω₁) ^ (-(s / 2)) * (min w ω.ω₂) ^ (-(s / 2)) *
        ((1 + (p.1 : ℝ)) ^ (-(s / 2)) * (1 + (p.2 : ℝ)) ^ (-(s / 2))) := by ring

/-- The shifted one-dimensional `p`-series is summable for `s > 2`. -/
theorem summable_one_add_nat_rpow_neg {s : ℝ} (hs : 2 < s) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-(s / 2))) := by
  have h := summable_one_div_nat_rpow.mpr (show (1 : ℝ) < s / 2 by linarith)
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n => ?_
  have hcast : (((n + 1 : ℕ) : ℝ)) = 1 + (n : ℝ) := by push_cast; ring
  show 1 / (((n + 1 : ℕ) : ℝ)) ^ (s / 2) = (1 + (n : ℝ)) ^ (-(s / 2))
  rw [hcast, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ)), one_div]

/-- The dominating product sequence is summable for `s > 2`. -/
theorem summable_barnesDominant {s w : ℝ} (hs : 2 < s) :
    Summable (barnesDominant (ω := ω) s w) := by
  have hf := summable_one_add_nat_rpow_neg hs
  have hnn : (0 : ℕ → ℝ) ≤ (fun n : ℕ => (1 + (n : ℝ)) ^ (-(s / 2))) :=
    fun n => Real.rpow_nonneg (by positivity) _
  have hprod := hf.mul_of_nonneg hf hnn hnn
  have hC := Summable.mul_left ((min w ω.ω₁) ^ (-(s / 2)) * (min w ω.ω₂) ^ (-(s / 2))) hprod
  exact hC

/-- Absolute summability of the Barnes double zeta series for `s > 2`. -/
theorem summable_barnesTerm {s w : ℝ} (hw : 0 < w) (hs : 2 < s) :
    Summable (barnesTerm (ω := ω) s w) := by
  refine Summable.of_norm_bounded (summable_barnesDominant (ω := ω) (w := w) hs) fun p => ?_
  have hnn : 0 ≤ barnesTerm (ω := ω) s w p :=
    Real.rpow_nonneg (barnesLambda_pos hw p).le _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact barnesTerm_le_dominant hw (by linarith) p

/-- The single-term Mellin integrand `t^(s-1) e^(-λt)` is integrable on
`Ioi 0` for `s > 0`, `λ > 0`: rescale the Gamma integrand. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-(lam * t))) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent hs
  have hsc : IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) * (lam * t) ^ (s - 1)) (Ioi 0) := by
    have hiff := integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 hlam
    have h0 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Ioi (lam * 0)) := by
      simpa using hbase
    exact hiff.mpr h0
  have hne : lam ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hmul := hsc.const_mul ((lam ^ (s - 1))⁻¹)
  refine IntegrableOn.congr_fun hmul ?_ measurableSet_Ioi
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  show (lam ^ (s - 1))⁻¹ * (Real.exp (-(lam * t)) * (lam * t) ^ (s - 1))
      = t ^ (s - 1) * Real.exp (-(lam * t))
  rw [Real.mul_rpow hlam.le ht0.le]
  have hrearr : (lam ^ (s - 1))⁻¹ *
        (Real.exp (-(lam * t)) * (lam ^ (s - 1) * t ^ (s - 1)))
      = ((lam ^ (s - 1))⁻¹ * lam ^ (s - 1)) *
        (Real.exp (-(lam * t)) * t ^ (s - 1)) := by ring
  rw [hrearr, inv_mul_cancel₀ hne, one_mul, mul_comm]

/-- Single-term Mellin formula: `∫₀^∞ t^(s-1) e^(-λt) dt = λ^(-s) Γ(s)`. -/
theorem integral_eq_lambda_rpow_neg_mul_gamma {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    (∫ t : ℝ in Ioi 0, t ^ (s - 1) * Real.exp (-(lam * t)))
      = lam ^ (-s) * Real.Gamma s := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hlam]
  congr 1
  rw [one_div, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]

/-- The norm integrals of the Mellin terms are summable for `s > 2`
(they are nonnegative on `Ioi 0`, so the norm integral is the integral). -/
theorem summable_integral_norm_mellinTerms {s w : ℝ} (hw : 0 < w) (hs : 2 < s) :
    Summable (fun p : ℕ × ℕ =>
      ∫ t : ℝ in Ioi 0, ‖t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t))‖) := by
  have hs0 : 0 < s := by linarith
  have hsum : Summable (fun p : ℕ × ℕ => Real.Gamma s * barnesTerm (ω := ω) s w p) :=
    Summable.mul_left _ (summable_barnesTerm (ω := ω) hw hs)
  refine hsum.congr fun p => ?_
  have hnorm : (∫ t : ℝ in Ioi 0,
        ‖t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t))‖)
      = ∫ t : ℝ in Ioi 0, t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
  show Real.Gamma s * barnesTerm (ω := ω) s w p = _
  rw [hnorm, integral_eq_lambda_rpow_neg_mul_gamma hs0 (barnesLambda_pos hw p)]
  unfold barnesTerm
  ring

/-- Pointwise geometric factorization of the Mellin integrand sum:
for `t > 0`, `∑' p, t^(s-1) e^(-λ(p)t)` equals the closed-form integrand
`t^(s-1) e^(-wt) / ((1-e^(-ω₁t))(1-e^(-ω₂t)))`. -/
theorem tsum_mellinIntegrand_eq {s w t : ℝ} (ht : 0 < t) :
    (∑' p : ℕ × ℕ, t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)))
      = t ^ (s - 1) * Real.exp (-(w * t)) /
        ((1 - Real.exp (-(ω.ω₁ * t))) * (1 - Real.exp (-(ω.ω₂ * t)))) := by
  set q₁ : ℝ := Real.exp (-(ω.ω₁ * t)) with hq₁def
  set q₂ : ℝ := Real.exp (-(ω.ω₂ * t)) with hq₂def
  have hq₁pos : 0 < q₁ := Real.exp_pos _
  have hq₂pos : 0 < q₂ := Real.exp_pos _
  have hq₁lt : q₁ < 1 := by
    rw [hq₁def, Real.exp_lt_one_iff]
    have hpos : 0 < ω.ω₁ * t := mul_pos ω.hω₁ ht
    linarith
  have hq₂lt : q₂ < 1 := by
    rw [hq₂def, Real.exp_lt_one_iff]
    have hpos : 0 < ω.ω₂ * t := mul_pos ω.hω₂ ht
    linarith
  have hterm : ∀ p : ℕ × ℕ,
      t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t))
        = (t ^ (s - 1) * Real.exp (-(w * t))) * (q₁ ^ p.1 * q₂ ^ p.2) := by
    intro p
    have e1 : Real.exp (-((p.1 : ℝ) * (ω.ω₁ * t))) = q₁ ^ p.1 := by
      rw [hq₁def, show -((p.1 : ℝ) * (ω.ω₁ * t)) = (p.1 : ℝ) * (-(ω.ω₁ * t)) by ring,
        Real.exp_nat_mul]
    have e2 : Real.exp (-((p.2 : ℝ) * (ω.ω₂ * t))) = q₂ ^ p.2 := by
      rw [hq₂def, show -((p.2 : ℝ) * (ω.ω₂ * t)) = (p.2 : ℝ) * (-(ω.ω₂ * t)) by ring,
        Real.exp_nat_mul]
    have harg : -((barnesLambda (ω := ω) w p) * t)
        = (-(w * t)) + (-((p.1 : ℝ) * (ω.ω₁ * t))) + (-((p.2 : ℝ) * (ω.ω₂ * t))) := by
      unfold barnesLambda
      ring
    rw [harg, Real.exp_add, Real.exp_add, e1, e2]
    ring
  have hgeo1 : Summable (fun n : ℕ => q₁ ^ n) :=
    summable_geometric_of_lt_one hq₁pos.le hq₁lt
  have hgeo2 : Summable (fun n : ℕ => q₂ ^ n) :=
    summable_geometric_of_lt_one hq₂pos.le hq₂lt
  have hprod : Summable (fun p : ℕ × ℕ => q₁ ^ p.1 * q₂ ^ p.2) :=
    hgeo1.mul_of_nonneg hgeo2 (fun n => pow_nonneg hq₁pos.le n)
      (fun n => pow_nonneg hq₂pos.le n)
  have hs1 : Summable (fun n : ℕ => ‖q₁ ^ n‖) := by
    refine hgeo1.congr fun n => ?_
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hq₁pos.le]
  have hs2 : Summable (fun n : ℕ => ‖q₂ ^ n‖) := by
    refine hgeo2.congr fun n => ?_
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hq₂pos.le]
  calc (∑' p : ℕ × ℕ, t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)))
      = ∑' p : ℕ × ℕ, (t ^ (s - 1) * Real.exp (-(w * t))) * (q₁ ^ p.1 * q₂ ^ p.2) :=
        tsum_congr hterm
    _ = (t ^ (s - 1) * Real.exp (-(w * t))) * (∑' p : ℕ × ℕ, q₁ ^ p.1 * q₂ ^ p.2) :=
        hprod.tsum_mul_left _
    _ = (t ^ (s - 1) * Real.exp (-(w * t))) *
        ((∑' n : ℕ, q₁ ^ n) * (∑' n : ℕ, q₂ ^ n)) := by
        rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    _ = t ^ (s - 1) * Real.exp (-(w * t)) / ((1 - q₁) * (1 - q₂)) := by
        rw [tsum_geometric_of_lt_one hq₁pos.le hq₁lt,
          tsum_geometric_of_lt_one hq₂pos.le hq₂lt]
        have h1ne : (1 : ℝ) - q₁ ≠ 0 := by linarith
        have h2ne : (1 : ℝ) - q₂ ≠ 0 := by linarith
        field_simp

/-- **Mellin formula for the convergent Barnes double zeta** (`s > 2`):
`Γ(s)·ζ₂(s;w,ω) = ∫₀^∞ t^(s-1) e^(-wt) /
((1-e^(-ω₁t))(1-e^(-ω₂t))) dt`. -/
theorem gamma_mul_barnesDoubleZeta_eq_integral {s w : ℝ} (hw : 0 < w) (hs : 2 < s) :
    Real.Gamma s * barnesDoubleZeta (ω := ω) s w
      = ∫ t : ℝ in Ioi 0, t ^ (s - 1) * Real.exp (-(w * t)) /
          ((1 - Real.exp (-(ω.ω₁ * t))) * (1 - Real.exp (-(ω.ω₂ * t)))) := by
  have hs0 : 0 < s := by linarith
  have hInt : ∀ p : ℕ × ℕ, IntegrableOn
      (fun t : ℝ => t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t))) (Ioi 0) :=
    fun p => integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 (barnesLambda_pos hw p)
  have htermInt : ∀ p : ℕ × ℕ,
      Real.Gamma s * barnesTerm (ω := ω) s w p
        = ∫ t : ℝ in Ioi 0, t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)) := by
    intro p
    rw [integral_eq_lambda_rpow_neg_mul_gamma hs0 (barnesLambda_pos hw p)]
    unfold barnesTerm
    ring
  calc Real.Gamma s * barnesDoubleZeta (ω := ω) s w
      = ∑' p : ℕ × ℕ, Real.Gamma s * barnesTerm (ω := ω) s w p := by
        rw [barnesDoubleZeta]
        exact ((summable_barnesTerm hw hs).tsum_mul_left _).symm
    _ = ∑' p : ℕ × ℕ, ∫ t : ℝ in Ioi 0,
          t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)) :=
        tsum_congr htermInt
    _ = ∫ t : ℝ in Ioi 0, ∑' p : ℕ × ℕ,
          t ^ (s - 1) * Real.exp (-(barnesLambda (ω := ω) w p * t)) :=
        integral_tsum_of_summable_integral_norm hInt
          (summable_integral_norm_mellinTerms hw hs)
    _ = ∫ t : ℝ in Ioi 0, t ^ (s - 1) * Real.exp (-(w * t)) /
          ((1 - Real.exp (-(ω.ω₁ * t))) * (1 - Real.exp (-(ω.ω₂ * t)))) :=
        setIntegral_congr_fun measurableSet_Ioi
          (fun t ht => tsum_mellinIntegrand_eq ht)

#print axioms barnesLambda_pos
#print axioms barnesTerm_le_dominant
#print axioms summable_one_add_nat_rpow_neg
#print axioms summable_barnesDominant
#print axioms summable_barnesTerm
#print axioms integrableOn_rpow_mul_exp_neg_mul_Ioi
#print axioms integral_eq_lambda_rpow_neg_mul_gamma
#print axioms summable_integral_norm_mellinTerms
#print axioms tsum_mellinIntegrand_eq
#print axioms gamma_mul_barnesDoubleZeta_eq_integral

end Imscribing.Millennium.Shintani

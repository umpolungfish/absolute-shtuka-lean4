import Mathlib

/-!
# Blocking arithmetic for the weld scale

Elementary facts about `n₀(Δ) = ⌈κ/Δ⌉ + 1` and `κ / n₀(Δ)`.
This module contains no operator theory and proves no spectral gap for any
transfer operator; a contraction estimate must be supplied by another module.
-/

namespace Uroboraeus.YangMills

noncomputable section

/-- Blocking constant `κ = 2 log(52/27)`. -/
def kappa : ℝ := 2 * Real.log (52 / 27)

theorem kappa_pos : 0 < kappa := by
  have h1 : (1 : ℝ) < 52 / 27 := by norm_num
  have h2 : 0 < Real.log (52 / 27) := Real.log_pos h1
  unfold kappa
  linarith

/-- Target contraction `q = e^{-κ}`. -/
def q4D : ℝ := Real.exp (-kappa)

theorem q4D_pos : 0 < q4D := Real.exp_pos _

theorem q4D_lt_one : q4D < 1 := by
  have h : Real.exp (-kappa) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by linarith [kappa_pos])
  simpa [q4D] using h

/-- Number of blocking steps. -/
def spectralBlockSteps (Δ : ℝ) : ℕ := Int.toNat ⌈kappa / Δ⌉ + 1

theorem spectralBlockSteps_pos (Δ : ℝ) : 0 < spectralBlockSteps Δ := by
  unfold spectralBlockSteps
  omega

/-- Per-step welded quantity. -/
def weldedGap (Δ : ℝ) : ℝ := kappa / (spectralBlockSteps Δ)

theorem spectralBlockSteps_cast (Δ : ℝ) (hΔ : 0 < Δ) :
    (spectralBlockSteps Δ : ℝ) = (⌈kappa / Δ⌉ : ℝ) + 1 := by
  have h0 : (0 : ℤ) ≤ ⌈kappa / Δ⌉ := Int.ceil_nonneg (div_pos kappa_pos hΔ).le
  have h1 : ((Int.toNat ⌈kappa / Δ⌉ : ℕ) : ℤ) = ⌈kappa / Δ⌉ := Int.toNat_of_nonneg h0
  have h2 : ((Int.toNat ⌈kappa / Δ⌉ : ℕ) : ℝ) = (⌈kappa / Δ⌉ : ℝ) := by
    rw [← Int.cast_natCast, h1]
  unfold spectralBlockSteps
  push_cast
  linarith [h2]

theorem spectralBlockSteps_bounds (Δ : ℝ) (hΔ : 0 < Δ) :
    kappa / Δ ≤ (spectralBlockSteps Δ : ℝ) - 1 ∧
    (spectralBlockSteps Δ : ℝ) - 1 < kappa / Δ + 1 := by
  have hc := spectralBlockSteps_cast Δ hΔ
  have hlo := Int.le_ceil (kappa / Δ)
  have hhi := Int.ceil_lt_add_one (kappa / Δ)
  constructor <;> linarith

theorem weldedGap_pos (Δ : ℝ) (hΔ : 0 < Δ) : 0 < weldedGap Δ :=
  div_pos kappa_pos (by exact_mod_cast spectralBlockSteps_pos Δ)

theorem weldedGap_lt_self (Δ : ℝ) (hΔ : 0 < Δ) : weldedGap Δ < Δ := by
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) := by
    exact_mod_cast spectralBlockSteps_pos Δ
  have hlo := (spectralBlockSteps_bounds Δ hΔ).1
  have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
  have hcancel : kappa / Δ * Δ = kappa := by field_simp
  have hmul : kappa ≤ Δ * ((spectralBlockSteps Δ : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hlo hΔ.le
    rw [mul_comm Δ (kappa / Δ), hcancel] at h
    exact h
  show kappa / (spectralBlockSteps Δ : ℝ) < Δ
  rw [div_lt_iff₀ hn]
  nlinarith [hmul, hΔ]

theorem weldedGap_gt_bound (Δ : ℝ) (hΔ : 0 < Δ) :
    Δ / (1 + 2 * Δ / kappa) < weldedGap Δ := by
  have hκ := kappa_pos
  have hκ' : kappa ≠ 0 := ne_of_gt hκ
  have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) := by
    exact_mod_cast spectralBlockSteps_pos Δ
  have hhi := (spectralBlockSteps_bounds Δ hΔ).2
  have hD : (0 : ℝ) < 1 + 2 * Δ / kappa := by positivity
  have hcancel : kappa / Δ * Δ = kappa := by field_simp
  have hexpand : kappa * (1 + 2 * Δ / kappa) = kappa + 2 * Δ := by
    field_simp <;> ring
  have hhi' : (spectralBlockSteps Δ : ℝ) < kappa / Δ + 2 := by linarith
  have hkey : Δ * (spectralBlockSteps Δ : ℝ) < kappa + 2 * Δ := by
    have h := mul_lt_mul_of_pos_right hhi' hΔ
    nlinarith [h, hcancel]
  show Δ / (1 + 2 * Δ / kappa) < kappa / (spectralBlockSteps Δ : ℝ)
  rw [div_lt_iff₀ hD, div_mul_eq_mul_div, lt_div_iff₀ hn, hexpand]
  exact hkey

#print axioms kappa_pos
#print axioms q4D_pos
#print axioms q4D_lt_one
#print axioms spectralBlockSteps_pos
#print axioms spectralBlockSteps_cast
#print axioms spectralBlockSteps_bounds
#print axioms weldedGap_pos
#print axioms weldedGap_lt_self
#print axioms weldedGap_gt_bound

end

end Uroboraeus.YangMills

namespace Imscribing.YangMills.SpectralWeld

noncomputable section

abbrev kappa : ℝ := Uroboraeus.YangMills.kappa

abbrev q4D : ℝ := Uroboraeus.YangMills.q4D

abbrev spectralBlockSteps (Δ : ℝ) : ℕ := Uroboraeus.YangMills.spectralBlockSteps Δ

theorem spectralBlockSteps_pos (Δ : ℝ) : 0 < spectralBlockSteps Δ :=
  Uroboraeus.YangMills.spectralBlockSteps_pos Δ

abbrev weldedSpectralGap (Δ : ℝ) : ℝ := Uroboraeus.YangMills.weldedGap Δ

theorem weldedSpectralGap_pos (Δ : ℝ) : 0 < weldedSpectralGap Δ :=
  div_pos Uroboraeus.YangMills.kappa_pos
    (by exact_mod_cast Uroboraeus.YangMills.spectralBlockSteps_pos Δ)

theorem weldedSpectralGap_lt {Δ : ℝ} (hΔ : 0 < Δ) : weldedSpectralGap Δ < Δ :=
  Uroboraeus.YangMills.weldedGap_lt_self Δ hΔ

theorem weldedSpectralGap_uniform_lower {Δ₀ Δ : ℝ} (hΔ₀ : 0 < Δ₀) (hle : Δ₀ ≤ Δ) :
    weldedSpectralGap Δ₀ ≤ weldedSpectralGap Δ := by
  have hdiv : Uroboraeus.YangMills.kappa / Δ ≤ Uroboraeus.YangMills.kappa / Δ₀ :=
    div_le_div_of_nonneg_left Uroboraeus.YangMills.kappa_pos.le hΔ₀ hle
  have hceil : ⌈Uroboraeus.YangMills.kappa / Δ⌉ ≤ ⌈Uroboraeus.YangMills.kappa / Δ₀⌉ :=
    Int.ceil_mono hdiv
  have hsteps : Uroboraeus.YangMills.spectralBlockSteps Δ ≤
      Uroboraeus.YangMills.spectralBlockSteps Δ₀ := by
    unfold Uroboraeus.YangMills.spectralBlockSteps
    omega
  show Uroboraeus.YangMills.kappa / (Uroboraeus.YangMills.spectralBlockSteps Δ₀ : ℝ) ≤
       Uroboraeus.YangMills.kappa / (Uroboraeus.YangMills.spectralBlockSteps Δ : ℝ)
  apply div_le_div_of_nonneg_left Uroboraeus.YangMills.kappa_pos.le
  · exact_mod_cast Uroboraeus.YangMills.spectralBlockSteps_pos Δ
  · exact_mod_cast hsteps

theorem exp_neg_kappa_eq_q4D : Real.exp (-kappa) = q4D := rfl

theorem spectral_block_contraction {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.exp (-Δ)) ^ (spectralBlockSteps Δ) < q4D := by
  have hb := (Uroboraeus.YangMills.spectralBlockSteps_bounds Δ hΔ).1
  have hpos : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) := by
    exact_mod_cast spectralBlockSteps_pos Δ
  have h1 : Uroboraeus.YangMills.kappa / Δ < (spectralBlockSteps Δ : ℝ) := by
    linarith [hb, hpos]
  have hlt : Uroboraeus.YangMills.kappa < Δ * (spectralBlockSteps Δ : ℝ) := by
    have h2 := (div_lt_iff₀ hΔ).mp h1
    rwa [mul_comm (spectralBlockSteps Δ : ℝ) Δ] at h2
  have hexp : Real.exp (-(Δ * (spectralBlockSteps Δ : ℝ))) <
      Real.exp (-Uroboraeus.YangMills.kappa) :=
    Real.exp_lt_exp.mpr (by linarith [hlt])
  have hpow : (Real.exp (-Δ)) ^ (spectralBlockSteps Δ) =
      Real.exp (-(Δ * (spectralBlockSteps Δ : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]
  exact hexp

def dobrushinAlpha (β : ℝ) : ℝ := 18 * (1 - Real.exp (-12 * β))

theorem dobrushinAlpha_lt_one_of_bound {β : ℝ} (hβ : β < Real.log (18 / 17) / 12) :
    dobrushinAlpha β < 1 := by
  have h12 : 12 * β < Real.log (18 / 17) := by linarith [hβ]
  have hlt : -(Real.log (18 / 17)) < -12 * β := by linarith [h12]
  have h2 : Real.exp (-(Real.log (18 / 17))) < Real.exp (-12 * β) :=
    Real.exp_lt_exp.mpr hlt
  have h3 : Real.exp (-(Real.log (18 / 17))) = 17 / 18 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 18 / 17)]
    norm_num
  rw [h3] at h2
  unfold dobrushinAlpha
  linarith [h2]

end

end Imscribing.YangMills.SpectralWeld
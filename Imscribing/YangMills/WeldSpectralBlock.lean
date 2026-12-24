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
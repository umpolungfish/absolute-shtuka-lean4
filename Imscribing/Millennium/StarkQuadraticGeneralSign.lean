/-
Copyright (c) 2025. All rights reserved.
-/
module
import Imscribing.Millennium.StarkQuadraticGeneral
import Imscribing.Millennium.StarkChirpGaussGeneral

/-!
# Unconditional Kronecker L-function central value for odd squarefree `D ≡ 1 (mod 4)`

`StarkQuadraticGeneral.kronecker_lfunction_deriv_zero` produced the rung

`2 * deriv (LFunction (quadChar D)) 0 = sqrt D * LFunction (quadChar D) 1`

conditional on the Gauss-sign hypothesis `0 < Re τ(χ_D)`, which in turn fed
`quadChar'_gaussSum_eq_sqrt`.  That sign was the single remaining gap between the
two completed proof chains:

* `StarkDualLimitGeneral` computes both limits of `sqrt t * chirpSum D t` as
  `t → 0⁺`: the theta-side limit is `1`, the raw chirp-phase side limit is
  `chirpPhaseSum D * (1 / sqrt D)`.
* `StarkChirpGaussGeneral` identifies `chirpPhaseSum D` with the Gauss sum
  `τ(χ_D) = gaussSum (quadChar' D) (stdAddChar D)` for squarefree odd `D`.

Equating the two limits forces `chirpPhaseSum D = sqrt D` in ℂ, so
`Re τ(χ_D) = sqrt D > 0`: the Gauss-sign hypothesis is discharged with no
remaining hypotheses.  Replaying the `kronecker_lfunction_deriv_zero` proof
with the discharged sign closes the general quadratic Stark rung
unconditionally: `0 sorry`, standard axioms only.
-/

noncomputable section

namespace Imscribing.Millennium.StarkQuadraticGeneralSign

open Complex Real ZMod AddChar DirichletCharacter
open Imscribing.Millennium.StarkDualLimitGeneral
open Imscribing.Millennium.StarkQuadraticGeneral

/-- **Gauss sign, discharged.** For squarefree odd `D` with `2 ≤ D` and
`D ≡ 1 (mod 4)`, the (unconditional) Gauss sum `τ(χ_D)` has positive real
part: equating the two matched limits of `sqrt t * chirpSum D t` forces
`chirpPhaseSum D = sqrt D`, hence `Re τ(χ_D) = sqrt D > 0`. -/
theorem gaussSum_re_pos (D : ℕ) [NeZero D] (hsq : Squarefree D) (hodd : Odd D)
    (h2 : 2 ≤ D) (hD4 : D % 4 = 1) :
    0 < (gaussSum (quadChar' D) (stdAddChar (N := D))).re := by
  have hD0 : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := sqrt_t_chirpSum_tendsto_one (Q := D) hD4
  have h2' := sqrt_t_chirpSum_tendsto_tau (Q := D)
  have hlim : (1 : ℂ) =
      chirpPhaseSum D * ((1 / Real.sqrt (D : ℝ) : ℝ) : ℂ) :=
    tendsto_nhds_unique h1 h2'
  have hne : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
  have hsqrtD : ((Real.sqrt (D : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (D : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hne, Complex.ofReal_one]
  have hc0 : ((1 / Real.sqrt (D : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) hne)
  have hphase : chirpPhaseSum D = ((Real.sqrt (D : ℝ) : ℝ) : ℂ) :=
    mul_right_cancel₀ hc0 (by rw [← hlim, hsqrtD])
  have hsign : 0 < (chirpPhaseSum D).re := by
    rw [hphase, Complex.ofReal_re]
    exact Real.sqrt_pos.mpr hD0
  have hgs : (gaussSum (quadChar' D) (stdAddChar (N := D))).re = (chirpPhaseSum D).re := by
    rw [Imscribing.Millennium.StarkChirpGaussGeneral.chirpPhaseSum_eq_gaussSum D
      (by omega) hodd hsq]
  rw [hgs]
  exact hsign

/-- **Unconditional Kronecker L-function central value** for squarefree odd
`D ≡ 1 (mod 4)`: `2 * (LFunction (quadChar D))' 0 = sqrt D * LFunction (quadChar D) 1`,
with the Gauss-sign hypothesis discharged by `gaussSum_re_pos`. -/
theorem kronecker_lfunction_deriv_zero_unconditional
    (D : ℕ) [NeZero D] (hsq : Squarefree D) (hodd : _root_.Odd D) (h2 : 2 ≤ D)
    (hD4 : D % 4 = 1) :
    2 * deriv (ZMod.LFunction (quadChar D)) 0 =
      ((Real.sqrt D : ℝ) : ℂ) * ZMod.LFunction (quadChar D) 1 := by
  have hco : (quadChar' D : ZMod D → ℂ) = quadChar D := by
    funext x
    exact quadChar_apply D x
  have hΦeven : Function.Even (quadChar' D : ZMod D → ℂ) :=
    fun x => quadChar_neg_one D hodd hD4 x
  have hΦ0 : (quadChar' D : ZMod D → ℂ) 0 = 0 := by
    show quadChar D 0 = 0
    simp only [quadChar, ZMod.val_zero]
    exact_mod_cast jacobiSym.zero_left (by omega)
  have hΦsum : ∑ j : ZMod D, (quadChar' D : ZMod D → ℂ) j = 0 :=
    quadChar'_sum_zero D hsq hodd h2
  have hrung := LFuncDerivZero.lfunction_deriv_zero_eq hΦeven hΦ0 hΦsum
  have hdft : 𝓕 (quadChar' D : ZMod D → ℂ) =
      (gaussSum (quadChar' D) (stdAddChar (N := D))) • (quadChar' D : ZMod D → ℂ) :=
    quadChar'_dft D hsq hodd h2 hD4
  have hG := quadChar'_gaussSum_eq_sqrt D hsq hodd h2 hD4
    (gaussSum_re_pos D hsq hodd h2 hD4)
  rw [← hco, hrung, hdft, LFunction_smul, hG]

end Imscribing.Millennium.StarkQuadraticGeneralSign

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkQuadraticGeneralSign.gaussSum_re_pos
#print axioms Imscribing.Millennium.StarkQuadraticGeneralSign.kronecker_lfunction_deriv_zero_unconditional

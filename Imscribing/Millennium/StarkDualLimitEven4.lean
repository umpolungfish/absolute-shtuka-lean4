/-
Copyright (c) 2025. All rights reserved.
-/
module
import Imscribing.Millennium.StarkDualLimitGeneral

/-!
# StarkDualLimitEven4 — the dual-limit engine at level `Q ≡ 0 (mod 4)`

`StarkDualLimitGeneral` runs the complete `t → 0⁺` engine at levels
`Q ≡ 1 (mod 4)`, where the odd part of the dual theta series carries the
constant phase `e^{-πiQ/2} = -i` and the chirp limit is `1`.

At levels `Q ≡ 0 (mod 4)` the same constant phase is `e^{-πiQ/2} = e^{-2πi(Q/4)} = 1`:
the odd part of the dual theta tends to `+1` instead of `-i`, the dual theta
limit is `2` instead of `1 - i`, and the chirp limit is `1 + i` instead of `1`.
Matching against the modulus-agnostic tau-side limit
`sqrt_t_chirpSum_tendsto_tau` then evaluates the quadratic Weyl sum
`chirpPhaseSum Q = ∑_x exp(2πi x²/Q) = (1 + i)·√Q`, the classical `N ≡ 0 (mod 4)`
Gauss-sum evaluation, with no remaining hypotheses.

This is the foundation for the `D = 4d` fundamental-discriminant family of the
general quadratic Stark rung (`d ≡ 2, 3 (mod 4)`), where the theta-side limit
`1 + i` replaces the `Q ≡ 1 (mod 4)` limit `1`.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Complex Real Filter Topology
open scoped Complex Real Topology
open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkAsympt
open Imscribing.Millennium.StarkDual
open Imscribing.Millennium.StarkTheta
open Imscribing.Millennium.StarkDualLimitGeneral

noncomputable section

namespace Imscribing.Millennium.StarkDualLimitEven4

variable (Q : ℕ) [NeZero Q]

/-! ## The odd dual term at `Q ≡ 0 (mod 4)` -/

/-- The odd `n = 2m+1` dual term at `Q ≡ 0 (mod 4)`: Gaussian times `+1`
(the constant phase `e^{-πiQ/2} = e^{-2πi(Q/4)}` is trivial), up to a decaying
deviation phase. -/
theorem dualOdd_term4 (hQ0 : Q % 4 = 0) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    dualTerm Q t ((2 * n + 1 : ℕ) : ℤ)
      = cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
            / (2 * (t ^ 2 + 4))) : ℂ))
        * cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ) := by
  have h := dualExponent_eq Q t ht ((2 * n + 1 : ℕ) : ℤ)
  have hcast : (((2 * n + 1 : ℕ) : ℤ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at h
  simp only [dualTerm]
  rw [h, Complex.exp_add, mul_comm (Complex.ofReal _) I]
  have hvs : Complex.ofReal (-π * ((Q : ℝ) * 2 / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2))
      = Complex.ofReal (((-((Q * (n * (n + 1)) : ℕ) : ℤ)) : ℝ) * 2 * π)
        + Complex.ofReal (-(π * (Q : ℝ) / 2))
        + Complex.ofReal (π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
            / (2 * (t ^ 2 + 4))) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1
    push_cast
    field_simp
    ring_nf
  rw [hvs, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  rw [exp_I_two_pi_natneg (Q * (n * (n + 1))), one_mul]
  have hint2 : cexp (I * (Complex.ofReal (-(π * (Q : ℝ) / 2)))) = 1 := by
    have h7 : Q = 4 * (Q / 4) := by omega
    have heq : (-(π * (Q : ℝ) / 2) : ℝ)
        = (((-((Q / 4 : ℕ) : ℤ)) : ℝ) * 2 * π) := by
      rw [Int.cast_natCast]
      have h1' : (Q : ℝ) = 4 * ((Q / 4 : ℕ) : ℝ) := by exact_mod_cast h7
      rw [h1']
      ring
    rw [heq, exp_I_two_pi_natneg (Q / 4)]
  rw [hint2]
  ring_nf
  push_cast
  ring_nf

/-- The odd part of the dual theta series at `Q ≡ 0 (mod 4)`: main Gaussian
half-sum with coefficient `+1`, plus the decaying deviation series. -/
theorem dualOdd_eq4 (hQ0 : Q % 4 = 0) (t : ℝ) (ht : 0 < t) :
    dualOdd Q t
      = ((2 * gaussSumHalf (4 * (Q : ℝ) * t / (t ^ 2 + 4)) : ℝ) : ℂ)
        + 2 * (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
              * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
            * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
              / (2 * (t ^ 2 + 4))) : ℂ)) - 1)) := by
  have ha0 : 0 < (Q : ℝ) * t / (t ^ 2 + 4) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos Q)) ht) (by positivity)
  have hsu : Summable (fun n : ℕ =>
      cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)) := by
    refine Summable.of_norm ?_
    exact (summable_oddGauss ((Q : ℝ) * t / (t ^ 2 + 4)) ha0).congr
      (fun n => by
        convert (rexp_norm_ofReal (-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2))).symm using 1 <;> push_cast <;> ring)
  have hsd : Summable (fun n : ℕ =>
      cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
        * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
          / (2 * (t ^ 2 + 4))) : ℂ)) - 1)) :=
    Summable.congr
      (Summable.mul_left (I : ℂ) (dualOdd_dev_summable Q t ht)) (fun n => by
        calc (I : ℂ) * ((I : ℂ) * cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ))))
            = ((I : ℂ) * (I : ℂ)) * (cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
                * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                  / (2 * (t ^ 2 + 4))) : ℂ)))) := by ring
          _ = -(cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
                * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                  / (2 * (t ^ 2 + 4))) : ℂ)))) := by rw [Complex.I_mul_I]; ring
          _ = cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
                * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                  / (2 * (t ^ 2 + 4))) : ℂ)) - 1) := by ring)
  have hsplit : (∑' n : ℕ, dualTerm Q t ((2 * n + 1 : ℕ) : ℤ))
      = (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
            * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ))
        + (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
              * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
            * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
              / (2 * (t ^ 2 + 4))) : ℂ)) - 1)) := by
    rw [← Summable.tsum_add hsu hsd]
    exact tsum_congr (fun n => by rw [dualOdd_term4 Q hQ0 t ht n]; ring)
  have hodd : ((2 * gaussSumHalf (4 * (Q : ℝ) * t / (t ^ 2 + 4)) : ℝ) : ℂ)
      = 2 * (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
            * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)) := by
    have hO : (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
          * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ))
        = ((gaussSumHalf (4 * ((Q : ℝ) * t / (t ^ 2 + 4))) : ℝ) : ℂ) := by
      convert oddMain_eq ((Q : ℝ) * t / (t ^ 2 + 4)) ha0 using 1 <;> push_cast <;> ring
    rw [hO]
    push_cast
    congr 2
    ring
  calc dualOdd Q t
      = 2 * (∑' n : ℕ, dualTerm Q t ((2 * n + 1 : ℕ) : ℤ)) := rfl
    _ = 2 * ((∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
              * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ))
          + (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)) - 1))) := by rw [hsplit]
    _ = ((2 * gaussSumHalf (4 * (Q : ℝ) * t / (t ^ 2 + 4)) : ℝ) : ℂ)
          + 2 * (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)) - 1)) := by
        rw [mul_add, ← hodd]

/-! ## The dual limits at `Q ≡ 0 (mod 4)` -/

/-- **The odd dual limit at `Q ≡ 0 (mod 4)`.** `√(t·Q)·dualOdd Q(t) → 1`. -/
theorem dualOdd_limit4 (hQ0 : Q % 4 = 0) :
    Tendsto (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualOdd Q t)) (𝓝[>] 0) (𝓝 1) := by
  have hcongr : (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualOdd Q t))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ((Real.sqrt ((Q : ℝ) * t) : ℂ)
          * ((2 * gaussSumHalf (4 * (Q : ℝ) * t / (t ^ 2 + 4)) : ℝ) : ℂ))
        + Real.sqrt ((Q : ℝ) * t) * (2 * (∑' n : ℕ,
          cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
            * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
              / (2 * (t ^ 2 + 4))) : ℂ)) - 1)))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [dualOdd_eq4 Q hQ0 t ht.1, mul_add]
  refine Tendsto.congr' hcongr.symm ?_
  have hcast : Tendsto (fun t : ℝ => ((Real.sqrt ((Q : ℝ) * t) : ℂ)
      * ((2 * gaussSumHalf (4 * (Q : ℝ) * t / (t ^ 2 + 4)) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 1) := by
    convert (Complex.ofRealCLM).continuous.continuousAt.tendsto.comp (gaussSumHalf2_scaled Q) using 1 <;> ext t <;> simp [Function.comp_def] <;> push_cast <;> ring_nf
  have hdev : Tendsto (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (2 * (∑' n : ℕ,
      cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4)) * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
        * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
          / (2 * (t ^ 2 + 4))) : ℂ)) - 1)))) (𝓝[>] 0) (𝓝 0) := by
    have hdevT := (dualOdd_dev_limit Q).const_mul (I : ℂ)
    rw [mul_zero] at hdevT
    refine Tendsto.congr' ?_ hdevT
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hts : (∑' n : ℕ, cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
            * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
          * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
            / (2 * (t ^ 2 + 4))) : ℂ)) - 1))
        = (I : ℂ) * (∑' n : ℕ, (I : ℂ) * cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
              * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
            * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
              / (2 * (t ^ 2 + 4))) : ℂ)))) := by
      rw [tsum_congr (fun n : ℕ => by
        calc cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)) - 1)
            = -(cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)))) := by ring
          _ = ((I : ℂ) * (I : ℂ)) * (cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)))) := by
                rw [Complex.I_mul_I]
                ring
          _ = (I : ℂ) * ((I : ℂ) * cexp ((-π * ((Q : ℝ) * t / (t ^ 2 + 4))
                  * (((2 * n + 1 : ℕ) : ℝ) ^ 2)) : ℂ)
              * (1 - cexp (I * ((π * (Q : ℝ) * (((2 * n + 1 : ℕ) : ℝ) ^ 2) * t ^ 2
                / (2 * (t ^ 2 + 4))) : ℂ)))) := by ring)]
      rw [Summable.tsum_mul_left (I : ℂ) (dualOdd_dev_summable Q t ht.1)]
    rw [hts]
    push_cast
    ring
  simpa using hcast.add hdev

/-- **The full dual theta limit at `Q ≡ 0 (mod 4)`.**
    `√(t·Q)·dualTheta Q(t) → 2`. -/
theorem dualTheta_limit4 (hQ0 : Q % 4 = 0) :
    Tendsto (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualTheta Q t)) (𝓝[>] 0)
      (𝓝 2) := by
  have hcongr : (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualTheta Q t))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualEven Q t)
        + Real.sqrt ((Q : ℝ) * t) * (dualOdd Q t)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [dualTheta_split Q t ht.1, mul_add]
  refine Tendsto.congr' hcongr.symm ?_
  have h1 := (dualEven_limit Q).add (dualOdd_limit4 Q hQ0)
  simpa [show (1 : ℂ) + 1 = 2 from by norm_num] using h1

/-! ## The chirp limit at `Q ≡ 0 (mod 4)` -/

/-- **The theta-side chirp limit at `Q ≡ 0 (mod 4)`.**
    `√t·(1/z^{1/2})·dualTheta Q(t) → 1 + i`. -/
theorem sqrt_t_chirp_theta_tendsto_one_plusI (hQ0 : Q % 4 = 0) :
    Tendsto (fun t : ℝ => Real.sqrt t *
      (1 / ((((t : ℂ) - 2 * I) / (Q : ℂ)) ^ ((1 : ℂ) / 2))) * (dualTheta Q t))
    (𝓝[>] 0) (𝓝 (1 + I)) := by
  have h1 : Tendsto (fun t : ℝ => 1 / ((((t : ℂ) - 2 * I) / (Q : ℂ)) ^ ((1 : ℂ) / 2)))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (Q : ℝ) : ℂ) * (1 + I) / 2)) :=
    inv_cpow_tendsto Q
  have h2 : Tendsto (fun t : ℝ => Real.sqrt ((Q : ℝ) * t) * (dualTheta Q t)) (𝓝[>] 0)
      (𝓝 2) := dualTheta_limit4 Q hQ0
  have hprod := h1.mul h2
  have hlimval : ((Real.sqrt (Q : ℝ) : ℂ) * (1 + I) / 2) * 2
      = (Real.sqrt (Q : ℝ) : ℂ) * (1 + I) := by
    field_simp
  rw [hlimval] at hprod
  have hconst := hprod.const_mul ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ)
  have hcanc : ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) * (Real.sqrt (Q : ℝ) : ℂ) = 1 := by
    norm_cast
    have hsq : (0 : ℝ) < Real.sqrt (Q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos Q))
    exact one_div_mul_cancel (ne_of_gt hsq)
  have hfin : ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ)
      * ((Real.sqrt (Q : ℝ) : ℂ) * (1 + I)) = (1 + I : ℂ) := by
    rw [← mul_assoc, hcanc, one_mul]
  rw [hfin] at hconst
  refine Tendsto.congr' ?_ hconst
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hs : Real.sqrt t / Real.sqrt ((Q : ℝ) * t) = 1 / Real.sqrt (Q : ℝ) :=
    sqrt_t_div_sqrt_t_mul_con Q t ht.1
  push_cast
  have hre : Real.sqrt t = (Real.sqrt t / Real.sqrt ((Q : ℝ) * t)) * Real.sqrt ((Q : ℝ) * t) := by
    have hsne : Real.sqrt ((Q : ℝ) * t) ≠ 0 := Real.sqrt_ne_zero'.2 (mul_pos (by exact_mod_cast (NeZero.pos Q) : (0:ℝ) < Q) ht.1)
    field_simp [hsne]
  have hreC : (Real.sqrt t : ℂ) = ((Real.sqrt t / Real.sqrt ((Q : ℝ) * t) : ℝ) : ℂ) * (Real.sqrt ((Q : ℝ) * t) : ℂ) := by
    exact_mod_cast hre
  rw [hreC]
  have hsC2 : ((Real.sqrt t / Real.sqrt ((Q : ℝ) * t) : ℝ) : ℂ) = ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) := by
    rw [hs]
  rw [hsC2]
  have hinvC : ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) = 1 / (Real.sqrt (Q : ℝ) : ℂ) := by
    rw [one_div, Complex.ofReal_inv, one_div]
  rw [hinvC]
  ring

/-- **The chirp limit at `Q ≡ 0 (mod 4)`.** `√t·chirpSum Q(t) → 1 + i`. -/
theorem sqrt_t_chirpSum_tendsto_one_plusI (hQ0 : Q % 4 = 0) :
    Tendsto (fun t : ℝ => Real.sqrt t * chirpSum Q t) (𝓝[>] 0) (𝓝 (1 + I)) := by
  refine Tendsto.congr' ?_ (sqrt_t_chirp_theta_tendsto_one_plusI Q hQ0)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [chirpSum_eq_chirp_lhs Q t, chirp_theta Q t ht.1]
  have hsum : (∑' n : ℤ, cexp (-↑π / ((↑t - 2 * I) / ↑Q) * ((n : ℂ) ^ 2))) = dualTheta Q t := by
    dsimp [dualTheta, dualTerm]
    apply tsum_congr
    intro n
    congr 1
    have hcne2 : (Q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (NeZero.pos Q))
    have htne : (↑t - 2 * I : ℂ) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      norm_num at him
    field_simp [hcne2, htne]
  rw [hsum]
  ring

/-! ## The even quadratic Weyl sum evaluation -/

/-- **Even quadratic Weyl sum evaluation (`Q ≡ 0 (mod 4)`), unconditional:**
    `∑_x exp(2πi x²/Q) = (1 + i)·√Q`.  The classical `N ≡ 0 (mod 4)` Gauss-sum
    evaluation, obtained by matching the theta-side limit `1 + i` against the
    modulus-agnostic tau-side limit. -/
theorem chirpPhaseSum_eq (hQ0 : Q % 4 = 0) :
    chirpPhaseSum Q = ((1 : ℂ) + I) * ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) := by
  have h1 := sqrt_t_chirpSum_tendsto_one_plusI Q hQ0
  have h2 := sqrt_t_chirpSum_tendsto_tau Q
  have hlim : (1 + I : ℂ) = chirpPhaseSum Q * ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) :=
    tendsto_nhds_unique h1 h2
  have hsne : (Real.sqrt (Q : ℝ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (by exact_mod_cast (NeZero.pos Q))
  have hc0 : ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have hz : (1 / Real.sqrt (Q : ℝ) : ℝ) ≠ 0 := div_ne_zero one_ne_zero hsne
    simpa [Complex.ofReal_ne_zero] using hz
  have hsqrtD : ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (Q : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel hsne, Complex.ofReal_one]
  exact mul_right_cancel₀ hc0 (by rw [← hlim, mul_assoc, hsqrtD, mul_one])

/-- The real part of the even quadratic Weyl sum is `+√Q > 0`. -/
theorem chirpPhaseSum_re_pos (hQ0 : Q % 4 = 0) :
    0 < (chirpPhaseSum Q).re := by
  rw [chirpPhaseSum_eq Q hQ0]
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (NeZero.pos Q)
  have hexp : (((1 : ℂ) + I) * ((Real.sqrt (Q : ℝ) : ℝ) : ℂ)).re = Real.sqrt (Q : ℝ) := by
    have hsplit : (((1 : ℂ) + I) * ((Real.sqrt (Q : ℝ) : ℝ) : ℂ))
        = ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) + ((Real.sqrt (Q : ℝ) : ℝ) : ℂ) * I := by ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hexp]
  exact Real.sqrt_pos.2 hQ

end Imscribing.Millennium.StarkDualLimitEven4

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkDualLimitEven4.chirpPhaseSum_eq
#print axioms Imscribing.Millennium.StarkDualLimitEven4.chirpPhaseSum_re_pos
#print axioms Imscribing.Millennium.StarkDualLimitEven4.dualOdd_eq4
#print axioms Imscribing.Millennium.StarkDualLimitEven4.dualOdd_limit4
#print axioms Imscribing.Millennium.StarkDualLimitEven4.dualOdd_term4
#print axioms Imscribing.Millennium.StarkDualLimitEven4.dualTheta_limit4
#print axioms Imscribing.Millennium.StarkDualLimitEven4.sqrt_t_chirpSum_tendsto_one_plusI
#print axioms Imscribing.Millennium.StarkDualLimitEven4.sqrt_t_chirp_theta_tendsto_one_plusI

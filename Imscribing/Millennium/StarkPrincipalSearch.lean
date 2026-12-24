/-
The principal-generator bound for the d = 2048 Stark class number.

Any generator of an ideal of norm at most 2045 can be multiplied by a power of
the fundamental unit ε so that its two real embeddings are bounded by ε and
2045. In the ω-basis this forces |v| ≤ 1 and |u| ≤ 3072, reducing principality
of a reduced form ideal to a finite search.
-/
import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

open scoped NumberField nonZeroDivisors
open Module Polynomial Real
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink
open Imscribing.Millennium.ClinkStarkBridge

noncomputable section
namespace Imscribing.Millennium.StarkPrincipalSearch

set_option maxHeartbeats 800000

lemma sqrtD_gt : 2040 < Real.sqrt (4190205 : ℝ) := by
  rw [Real.lt_sqrt] <;> norm_num

lemma sqrtD_lt : Real.sqrt (4190205 : ℝ) < 2047 := by
  rw [Real.sqrt_lt] <;> norm_num

lemma epsilonReal_gt_one : 1 < epsilonReal 2048 := by
  unfold epsilonReal
  nlinarith [sqrtD_gt]

lemma epsilonReal_lt : epsilonReal 2048 < 2047 := by
  unfold epsilonReal
  nlinarith [sqrtD_lt]

/-- Choose an integer power of a base `b > 1` landing in `[1, b)`. -/
lemma exists_int_zpow_mem {x b : ℝ} (hx : 0 < x) (hb : 1 < b) :
    ∃ n : ℤ, 1 ≤ x * b ^ n ∧ x * b ^ n < b := by
  let L : ℝ := Real.log b
  have hL : 0 < L := Real.log_pos hb
  let n : ℤ := Int.ceil (-Real.log x / L)
  have hnle : (-Real.log x / L) ≤ (n : ℝ) := Int.le_ceil _
  have hnlt : (n : ℝ) < (-Real.log x / L) + 1 := Int.ceil_lt_add_one _
  have hmul_le : (-Real.log x / L) * L ≤ (n : ℝ) * L :=
    mul_le_mul_of_nonneg_right hnle (le_of_lt hL)
  have hmul_lt : (n : ℝ) * L < (-Real.log x / L + 1) * L :=
    mul_lt_mul_of_pos_right hnlt hL
  have h0le : 0 ≤ Real.log x + (n : ℝ) * L := by
    have hdiv : (-Real.log x / L) * L = -Real.log x := by field_simp [ne_of_gt hL]
    dsimp [L] at hmul_le ⊢
    rw [hdiv] at hmul_le
    linarith
  have hltL : Real.log x + (n : ℝ) * L < L := by
    have hdiv : (-Real.log x / L + 1) * L = -Real.log x + L := by field_simp [ne_of_gt hL]
    dsimp [L] at hmul_lt ⊢
    rw [hdiv] at hmul_lt
    linarith
  refine ⟨n, ?_, ?_⟩
  · have hy : 0 < x * b ^ n := by positivity
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (Real.log (x * b ^ n)) := Real.exp_le_exp.mpr (by
        rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (by positivity : 0 < b ^ n))]
        rw [show b ^ n = b ^ (n : ℝ) by exact (Real.rpow_intCast b n).symm]
        rw [Real.log_rpow (by linarith : 0 < b)]
        dsimp [L] at h0le ⊢
        linarith)
      _ = x * b ^ n := Real.exp_log hy
  · have hy : 0 < x * b ^ n := by positivity
    calc
      x * b ^ n = Real.exp (Real.log (x * b ^ n)) := (Real.exp_log hy).symm
      _ < Real.exp (Real.log b) := Real.exp_lt_exp.mpr (by
        rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (by positivity : 0 < b ^ n))]
        rw [show b ^ n = b ^ (n : ℝ) by exact (Real.rpow_intCast b n).symm]
        rw [Real.log_rpow (by linarith : 0 < b)]
        dsimp [L] at hltL ⊢
        linarith)
      _ = b := Real.exp_log (by linarith : 0 < b)

/-- The positive real embedding of ω is (1 + √D)/2. -/
lemma real_embedding_omega : real_embedding_F omegaF = (1 + Real.sqrt (4190205 : ℝ)) / 2 := by
  have h₁ : real_embedding_F ((2 : F) * omegaF) = (1 + Real.sqrt 4190205 : ℝ) := by
    calc
      real_embedding_F ((2 : F) * omegaF)
        = real_embedding_F (1 + (AdjoinRoot.root polyF : F)) := by
          -- 2 · ω = 1 + root
          have h₂ : (2 : F) * omegaF = 1 + (AdjoinRoot.root polyF : F) := by
            rw [show omegaF = (1 + (AdjoinRoot.root polyF : F)) / 2 by rw [omegaF]]
            field_simp
            <;> ring_nf
          rw [h₂]
        _ = real_embedding_F (1 : F) + real_embedding_F ((AdjoinRoot.root polyF : F)) := by rw [map_add]
        _ = (1 : ℝ) + Real.sqrt 4190205 := by
          rw [map_one]
          <;> rw [realEmbedding_root]
          <;> norm_num
  -- Therefore σ(ω) = (1 + √D) / 2
  have h₂ : real_embedding_F ((2 : F) * omegaF) = (2 : ℝ) * real_embedding_F omegaF := by
    calc
      real_embedding_F ((2 : F) * omegaF)
        = real_embedding_F (2 : F) * real_embedding_F omegaF := by rw [map_mul]
      _ = 2 * real_embedding_F omegaF := by
        have h₃ : real_embedding_F (2 : F) = 2 := by
          calc
            real_embedding_F (2 : F) = real_embedding_F ((1 : F) + (1 : F)) := by norm_num
            _ = real_embedding_F (1 : F) + real_embedding_F (1 : F) := by rw [map_add]
            _ = 1 + 1 := by simp [map_one]
            _ = 2 := by norm_num
        rw [h₃]
        <;> norm_num
  -- 2 * real_embedding_F omegaF = 1 + Real.sqrt 4190205
  have h₃ : (2 : ℝ) * real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) := by
    calc
      (2 : ℝ) * real_embedding_F omegaF = real_embedding_F ((2 : F) * omegaF) := by
        rw [h₂]
        <;> ring_nf
      _ = (1 + Real.sqrt 4190205 : ℝ) := by rw [h₁]
  -- Divide both sides by 2: real_embedding_F omegaF = (1 + Real.sqrt 4190205) / 2
  have h₄ : real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) / 2 := by
    have h₅ : (2 : ℝ) * real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) := h₃
    have h₆ : real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) / 2 := by
      have h₇ : real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) / 2 := by
        -- Use linear arithmetic to solve for real_embedding_F omegaF
        have h₈ : (2 : ℝ) * real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) := h₅
        have h₉ : real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) / 2 := by
          -- Divide both sides by 2
          have h₁₀ : real_embedding_F omegaF = (1 + Real.sqrt 4190205 : ℝ) / 2 := by
            linarith
          exact h₁₀
        exact h₉
      exact h₇
    exact h₆
  exact h₄
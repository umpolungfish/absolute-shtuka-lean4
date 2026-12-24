import Imscribing.Millennium.BSD_W11a1_Modularity
import Imscribing.Millennium.BSD_W11a1_HeckeBase

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups ArithmeticFunction.sigma
  CongruenceSubgroup
open Complex Filter Topology Metric

/-!
# Explicit Weight-2,4,6 Modular Forms on `Γ₀(11)` and `X₀(11)` Differential Equations

Constructs the modular forms `E₄(τ)`, `E₄(11τ)`, `E₂,₁₁(τ) = (11 E₂(11τ) - E₂(τ)) / 2`,
`X₄ ∈ M₄(Γ₀(11))`, and `Y₆ ∈ M₆(Γ₀(11))`, proves the Sturm bound on `M_{2k}(Γ₀(11))` from
`gamma0_11_cusp_vanishing_zero`, and proves the exact `PowerSeries ℚ` Weierstrass and
differential equations parameterizing `W11a1_optimal_int` (`X₀(11)`).
-/

/-! ## Section 1: Computable `q`-Coefficient Arithmetic up to Order 12 -/

def mulOneSubSq13 (m : ℕ) (v : List ℤ) : List ℤ :=
  List.zipWith (· + ·)
    (List.zipWith (fun x y => x - 2 * y) v (List.replicate m 0 ++ v))
    (List.replicate (2 * m) 0 ++ v)

def poly11List13 : ℕ → List ℤ
  | 0 => [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | N + 1 => mulOneSubSq13 (11 * (N + 1)) (mulOneSubSq13 (N + 1) (poly11List13 N))

def c11Small13 (k : ℕ) : ℤ :=
  (poly11List13 k).getD k 0

def sigmaNat (k n : ℕ) : ℕ :=
  ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n), d ^ k

def E4_int (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (sigmaNat 3 n : ℤ)

def E4_11_int (n : ℕ) : ℤ :=
  if n = 0 then 1 else if 11 ∣ n then 240 * (sigmaNat 3 (n / 11) : ℤ) else 0

def B2_int (n : ℕ) : ℤ :=
  if n = 0 then 0 else (sigmaNat 3 n : ℤ) - (if 11 ∣ n then (sigmaNat 3 (n / 11) : ℤ) else 0)

def E2_11_int (n : ℕ) : ℤ :=
  if n = 0 then 5 else 12 * ((sigmaNat 1 n : ℤ) - (if 11 ∣ n then 11 * (sigmaNat 1 (n / 11) : ℤ) else 0))

def A_int (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  E2_11_int n + 8 * c n

def cauchyZ (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

def cauchyQ (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), a j * b (n - j)

def X4_rat_of (c : ℕ → ℤ) (n : ℕ) : ℚ :=
  (-3025 * (E4_int n : ℚ) + 719950 * (B2_int n : ℚ) + 123 * (cauchyZ (A_int c) (A_int c) n : ℚ) -
    3730 * (cauchyZ (A_int c) c n : ℚ) + 17850 * (cauchyZ c c n : ℚ)) / 50

def V_rat_of (c : ℕ → ℤ) (n : ℕ) : ℚ :=
  (17 * (c n : ℚ) - (E2_11_int n : ℚ)) / 5

def Y6_rat_of (c : ℕ → ℤ) (n : ℕ) : ℚ :=
  let c2 := cauchyZ c c
  let c3 := cauchyZ c2 c
  60 * (c3 n : ℚ) + cauchyQ (V_rat_of c) (fun k => X4_rat_of c k - 16 * (c2 k : ℚ)) n

def W12_rat_of (c : ℕ → ℤ) (n : ℕ) : ℚ :=
  let cQ : ℕ → ℚ := fun k => (c k : ℚ)
  let f2 := cauchyQ cQ cQ
  let f3 := cauchyQ f2 cQ
  let f4 := cauchyQ f2 f2
  let f6 := cauchyQ f3 f3
  let x := X4_rat_of c
  let y := Y6_rat_of c
  let x2 := cauchyQ x x
  let x3 := cauchyQ x2 x
  (cauchyQ y y n + cauchyQ y f3 n) -
    (x3 n - cauchyQ x2 f2 n - 10 * cauchyQ x f4 n - 20 * f6 n)

def W8_rat_of (c : ℕ → ℤ) (n : ℕ) : ℚ :=
  let cQ : ℕ → ℚ := fun k => (c k : ℚ)
  let dx : ℕ → ℚ := fun k => (k : ℚ) * X4_rat_of c k
  let df : ℕ → ℚ := fun k => (k : ℚ) * cQ k
  let f2 := cauchyQ cQ cQ
  let f3 := cauchyQ f2 cQ
  (cauchyQ cQ dx n - 2 * cauchyQ (X4_rat_of c) df n) -
    cauchyQ cQ (fun k => 2 * Y6_rat_of c k + f3 k) n

set_option maxHeartbeats 1000000 in
theorem W12_rat_small_zero : ∀ n ∈ Finset.range 13, W12_rat_of c11Small13 n = 0 := by
  intro n hn
  have hn13 : n < 13 := by simpa using hn
  interval_cases n
  all_goals native_decide

set_option maxHeartbeats 1000000 in
theorem W8_rat_small_zero : ∀ n ∈ Finset.range 9, W8_rat_of c11Small13 n = 0 := by
  intro n hn
  have hn9 : n < 9 := by simpa using hn
  interval_cases n
  all_goals native_decide

private lemma mulOneSubSq13_length (m : ℕ) (v : List ℤ) (hv : v.length = 13) :
    (mulOneSubSq13 m v).length = 13 := by
  dsimp [mulOneSubSq13]
  simp [hv]

private lemma poly11List13_length (N : ℕ) : (poly11List13 N).length = 13 := by
  induction N with
  | zero => decide
  | succ N ih =>
      exact mulOneSubSq13_length _ _ (mulOneSubSq13_length _ _ ih)

private lemma mulOneSubSq13_getD (m : ℕ) (v : List ℤ) (hv : v.length = 13) {k : ℕ} (hk : k < 13) :
    (mulOneSubSq13 m v).getD k 0 =
      v.getD k 0 - 2 * (if m ≤ k then v.getD (k - m) 0 else 0) +
        (if 2 * m ≤ k then v.getD (k - 2 * m) 0 else 0) := by
  dsimp [mulOneSubSq13]
  have hlen1 : (List.zipWith (fun x y => x - 2 * y) v (List.replicate m 0 ++ v)).length = 13 := by
    simp [hv]
  have hk1 : k < (List.zipWith (fun x y => x - 2 * y) v (List.replicate m 0 ++ v)).length := by
    rw [hlen1]; exact hk
  have hk2 : k < (List.replicate (2 * m) 0 ++ v).length := by
    simp [hv]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
  simp only [Option.map_some, Option.bind_some, Option.getD_some]
  have hk_v : k < v.length := by rw [hv]; exact hk
  rw [List.getElem_zipWith]
  simp only [List.getElem_append, List.length_replicate]
  by_cases h1 : k < m
  · have h2 : k < 2 * m := by omega
    have z1 : (List.replicate m (0 : ℤ)).getD k 0 = 0 := List.getD_replicate (0 : ℤ) h1
    rw [List.getD_eq_getElem (List.replicate m (0 : ℤ)) 0 (by simpa using h1)] at z1
    have z2 : (List.replicate (2 * m) (0 : ℤ)).getD k 0 = 0 := List.getD_replicate (0 : ℤ) h2
    rw [List.getD_eq_getElem (List.replicate (2 * m) (0 : ℤ)) 0 (by simpa using h2)] at z2
    rw [dif_pos h1, dif_pos h2, z1, z2, List.getD_eq_getElem _ _ hk_v,
      if_neg (by omega : ¬ m ≤ k), if_neg (by omega : ¬ 2 * m ≤ k)]
  · by_cases h2 : k < 2 * m
    · have hle1 : m ≤ k := by omega
      have hvDm : v.getD (k - m) 0 = v[k - m] := List.getD_eq_getElem v 0 (by rw [hv]; omega)
      have z2 : (List.replicate (2 * m) (0 : ℤ)).getD k 0 = 0 := List.getD_replicate (0 : ℤ) h2
      rw [List.getD_eq_getElem (List.replicate (2 * m) (0 : ℤ)) 0 (by simpa using h2)] at z2
      rw [dif_neg h1, dif_pos h2, z2, List.getD_eq_getElem _ _ hk_v, hvDm,
        if_pos hle1, if_neg (by omega : ¬ 2 * m ≤ k)]
    · have hle1 : m ≤ k := by omega
      have hle2 : 2 * m ≤ k := by omega
      have hvDm : v.getD (k - m) 0 = v[k - m] := List.getD_eq_getElem v 0 (by rw [hv]; omega)
      have hvD2 : v.getD (k - 2 * m) 0 = v[k - 2 * m] := List.getD_eq_getElem v 0 (by rw [hv]; omega)
      rw [dif_neg h1, dif_neg h2, List.getD_eq_getElem _ _ hk_v, hvDm, hvD2,
        if_pos hle1, if_pos hle2]

private lemma coeff_mul_one_sub_X_pow_sq' (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m) * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - 2 * (if m ≤ k then P.coeff (k - m) else 0) +
        (if 2 * m ≤ k then P.coeff (k - 2 * m) else 0) := by
  have h1 : ∀ Q : Polynomial ℤ, ∀ j : ℕ,
      (Q * (1 - Polynomial.X ^ m)).coeff j =
        Q.coeff j - (if m ≤ j then Q.coeff (j - m) else 0) := by
    intro Q j
    rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul]
    by_cases hmj : m ≤ j
    · rw [if_pos hmj]
      congr 1
      rw [Finset.sum_eq_single (j - m, m)]
      · simp
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_X_pow, if_neg (fun hxm => hne (Prod.ext (by omega) hxm)), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmj)) hnot
    · rw [if_neg hmj]
      have h0 : ∑ x ∈ Finset.antidiagonal j, Q.coeff x.1 * (Polynomial.X ^ m).coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [h0, sub_zero]
  rw [h1, h1]
  split_ifs with ha hb
  · rw [h1, if_pos (by omega), show k - m - m = k - 2 * m from by omega]; ring
  · rw [h1, if_neg (by omega)]; ring
  · omega
  · ring

private lemma poly11_coeff_eq_poly11List13 (N k : ℕ) (hk : k < 13) :
    (poly11 N).coeff k = (poly11List13 N).getD k 0 := by
  induction N generalizing k with
  | zero =>
      have h0 : poly11 0 = Polynomial.X := by simp [poly11]
      rw [h0, Polynomial.coeff_X]
      rcases k with _ | _ | k
      · simp [poly11List13]
      · simp [poly11List13]
      · simp [poly11List13]
        have hk2 : k + 2 < 13 := hk
        have hk11 : k < 11 := by omega
        interval_cases k <;> decide
  | succ N ih =>
      have hsucc : poly11 (N + 1) =
          (poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1))) *
            (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
        dsimp [poly11]
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        ring
      rw [hsucc, coeff_mul_one_sub_X_pow_sq']
      simp only [poly11List13]
      rw [mulOneSubSq13_getD (11 * (N + 1)) _ (mulOneSubSq13_length _ _ (poly11List13_length N)) hk]
      have hstep : ∀ j < 13,
          (poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1))).coeff j =
            (mulOneSubSq13 (N + 1) (poly11List13 N)).getD j 0 := by
        intro j hj
        rw [coeff_mul_one_sub_X_pow_sq', mulOneSubSq13_getD (N + 1) _ (poly11List13_length N) hj]
        rw [ih j hj]
        congr 1
        · congr 1
          split_ifs with h1
          · rw [ih (j - (N + 1)) (by omega)]
          · rfl
        · split_ifs with h2
          · rw [ih (j - 2 * (N + 1)) (by omega)]
          · rfl
      rw [hstep k hk]
      congr 1
      · congr 1
        split_ifs with h1
        · rw [hstep (k - 11 * (N + 1)) (by omega)]
        · rfl
      · split_ifs with h2
        · rw [hstep (k - 2 * (11 * (N + 1))) (by omega)]
        · rfl

lemma c11_eq_c11Small13 {k : ℕ} (hk : k < 13) : c11 k = c11Small13 k := by
  dsimp [c11, c11Small13]
  exact poly11_coeff_eq_poly11List13 k k hk

lemma sigmaNat_eq_sigma {k n : ℕ} (hn : 0 < n) :
    sigmaNat k n = σ k n := by
  rw [ArithmeticFunction.sigma_apply]
  dsimp [sigmaNat]
  rfl

noncomputable section

/-! ## Section 2: Fricke Involution `w11`, `mul11`, and `Γ₀(11)` Conjugation -/

def mul11 (z : ℍ) : ℍ :=
  ⟨11 * (z : ℂ), by
    rw [← Complex.ofReal_ofNat 11, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos (by norm_num) z.im_pos⟩

def w11 (z : ℍ) : ℍ :=
  ModularGroup.S • mul11 z

lemma coe_ne_zero_H (z : ℍ) : (z : ℂ) ≠ 0 :=
  fun h0 => z.im_pos.ne' (by simpa using congrArg Complex.im h0)

lemma mul11_coe (z : ℍ) : (mul11 z : ℂ) = 11 * (z : ℂ) := rfl

lemma w11_coe (z : ℍ) : (w11 z : ℂ) = -1 / (11 * (z : ℂ)) := by
  rw [w11, sl_smul_coe_hecke]
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  rw [hS00, hS01, hS10, hS11]
  simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add, one_mul, add_zero]
  rw [mul11_coe]

lemma w11_involutive (z : ℍ) : w11 (w11 z) = z := by
  apply UpperHalfPlane.ext
  rw [w11_coe, w11_coe]
  have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
  field_simp [hz]

lemma mul11_w11 (z : ℍ) : mul11 (w11 z) = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  rw [mul11_coe, w11_coe, sl_smul_coe_hecke]
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  rw [hS00, hS01, hS10, hS11]
  simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add, one_mul, add_zero]
  have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
  field_simp [hz]

lemma S_smul_eq_w11_heckeDivPt (z : ℍ) :
    ModularGroup.S • z = w11 (heckeDivPt 11 0 z) := by
  rw [w11]
  congr 1
  apply UpperHalfPlane.ext
  change (z : ℂ) = 11 * (((z : ℂ) + (0 : ℤ)) / (11 : ℕ))
  norm_num
  ring

lemma gamma0_dvd_11 (γ : CongruenceSubgroup.Gamma0 11) :
    (11 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (CongruenceSubgroup.Gamma0_mem.mp γ.prop)

def mul11ConjSL (γ : CongruenceSubgroup.Gamma0 11) : SL(2, ℤ) :=
  let g := (γ : SL(2, ℤ))
  let c' := g 1 0 / 11
  ⟨!![g 0 0, 11 * g 0 1; c', g 1 1], by
    have hc' : 11 * c' = g 1 0 := Int.mul_ediv_cancel' (gamma0_dvd_11 γ)
    have hdet : g.1.det = 1 := g.prop
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hdet - g 0 1 * hc'⟩

lemma mul11ConjSL_10 (γ : CongruenceSubgroup.Gamma0 11) :
    11 * (mul11ConjSL γ 1 0 : ℤ) = (γ : SL(2, ℤ)) 1 0 :=
  Int.mul_ediv_cancel' (gamma0_dvd_11 γ)

lemma mul11_gamma0_smul (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    mul11 ((γ : SL(2, ℤ)) • z) = mul11ConjSL γ • mul11 z := by
  apply UpperHalfPlane.ext
  rw [mul11_coe, sl_smul_coe_hecke, sl_smul_coe_hecke, mul11_coe]
  have hden1 : slDenom (γ : SL(2, ℤ)) z ≠ 0 := slDenom_ne_zero_hecke _ z
  have hden2 : slDenom (mul11ConjSL γ) (mul11 z) ≠ 0 := slDenom_ne_zero_hecke _ (mul11 z)
  rw [slDenom_eval_hecke] at hden1 hden2
  rw [mul11_coe] at hden2
  have hc' : ((mul11ConjSL γ 1 0 : ℤ) : ℂ) * 11 = (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) := by
    calc ((mul11ConjSL γ 1 0 : ℤ) : ℂ) * 11
        = 11 * ((mul11ConjSL γ 1 0 : ℤ) : ℂ) := mul_comm _ _
      _ = (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) := by exact_mod_cast mul11ConjSL_10 γ
  have ha : (mul11ConjSL γ 0 0 : ℤ) = (γ : SL(2, ℤ)) 0 0 := rfl
  have hb : (mul11ConjSL γ 0 1 : ℤ) = 11 * (γ : SL(2, ℤ)) 0 1 := rfl
  have hd : (mul11ConjSL γ 1 1 : ℤ) = (γ : SL(2, ℤ)) 1 1 := rfl
  rw [ha, hb, hd]
  push_cast
  rw [show ((↑(mul11ConjSL γ 1 0) : ℂ) * (11 * (z : ℂ))) =
        ((↑(mul11ConjSL γ 1 0) : ℂ) * 11) * (z : ℂ) from by ring, hc']
  rw [show (↑((γ : SL(2, ℤ)) 0 0) * (11 * (z : ℂ)) + 11 * ↑((γ : SL(2, ℤ)) 0 1) : ℂ)
        = 11 * (↑((γ : SL(2, ℤ)) 0 0) * (z : ℂ) + ↑((γ : SL(2, ℤ)) 0 1)) from by ring]
  exact (mul_div_assoc (11 : ℂ) _ _).symm

lemma slDenom_mul11ConjSL (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    slDenom (mul11ConjSL γ) (mul11 z) = slDenom (γ : SL(2, ℤ)) z := by
  rw [slDenom_eval_hecke, slDenom_eval_hecke, mul11_coe]
  have hc' : 11 * ((mul11ConjSL γ 1 0 : ℤ) : ℂ) = (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) := by
    exact_mod_cast mul11ConjSL_10 γ
  have hd : (mul11ConjSL γ 1 1 : ℤ) = (γ : SL(2, ℤ)) 1 1 := rfl
  rw [hd]
  linear_combination (z : ℂ) * hc'

def w11ConjGamma0 (γ : CongruenceSubgroup.Gamma0 11) : CongruenceSubgroup.Gamma0 11 :=
  let g := (γ : SL(2, ℤ))
  let c' := g 1 0 / 11
  let M : SL(2, ℤ) :=
    ⟨!![g 1 1, -c'; -11 * g 0 1, g 0 0], by
      have hc' : 11 * c' = g 1 0 := Int.mul_ediv_cancel' (gamma0_dvd_11 γ)
      have hdet : g.1.det = 1 := g.prop
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination hdet - g 0 1 * hc'⟩
  ⟨M, by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨-g 0 1, ?_⟩
    change -11 * g 0 1 = 11 * (-g 0 1)
    ring⟩

lemma w11_gamma0_smul (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    w11 ((γ : SL(2, ℤ)) • z) = (w11ConjGamma0 γ : SL(2, ℤ)) • w11 z := by
  apply UpperHalfPlane.ext
  rw [w11_coe, sl_smul_coe_hecke, sl_smul_coe_hecke, w11_coe]
  have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
  have hgz : (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ≠ 0 := coe_ne_zero_H _
  have hden1 : slDenom (γ : SL(2, ℤ)) z ≠ 0 := slDenom_ne_zero_hecke _ z
  have hden2 : slDenom (w11ConjGamma0 γ : SL(2, ℤ)) (w11 z) ≠ 0 := slDenom_ne_zero_hecke _ (w11 z)
  rw [slDenom_eval_hecke] at hden1 hden2
  rw [w11_coe] at hden2
  have hnum_ne : ((γ : SL(2, ℤ)) 0 0 : ℂ) * (z : ℂ) + ((γ : SL(2, ℤ)) 0 1 : ℂ) ≠ 0 := by
    intro h0
    apply hgz
    rw [sl_smul_coe_hecke, h0, zero_div]
  have hc' : 11 * ((γ : SL(2, ℤ)) 1 0 / 11 : ℤ) = (γ : SL(2, ℤ)) 1 0 :=
    Int.mul_ediv_cancel' (gamma0_dvd_11 γ)
  have hc'C : (11 : ℂ) * (((γ : SL(2, ℤ)) 1 0 / 11 : ℤ) : ℂ) = (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) := by
    exact_mod_cast hc'
  have h00 : ((w11ConjGamma0 γ : SL(2, ℤ)) 0 0 : ℤ) = (γ : SL(2, ℤ)) 1 1 := rfl
  have h01 : ((w11ConjGamma0 γ : SL(2, ℤ)) 0 1 : ℤ) = -((γ : SL(2, ℤ)) 1 0 / 11) := rfl
  have h10 : ((w11ConjGamma0 γ : SL(2, ℤ)) 1 0 : ℤ) = -11 * (γ : SL(2, ℤ)) 0 1 := rfl
  have h11 : ((w11ConjGamma0 γ : SL(2, ℤ)) 1 1 : ℤ) = (γ : SL(2, ℤ)) 0 0 := rfl
  rw [h10, h11] at hden2
  rw [h00, h01, h10, h11]
  push_cast at hden2 ⊢
  field_simp [hz, hden1, hden2, hnum_ne]
  have hfac : ((γ : SL(2, ℤ)) 0 1 : ℂ) + ((γ : SL(2, ℤ)) 0 0 : ℂ) * (z : ℂ) =
      ((γ : SL(2, ℤ)) 0 0 : ℂ) * (z : ℂ) + (γ : SL(2, ℤ)) 0 1 := by
    ring
  rw [hfac, mul_div_cancel_left₀ _ hnum_ne]
  linear_combination (z : ℂ) * hc'C

lemma slDenom_w11ConjGamma0 (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)⁻¹ * slDenom (w11ConjGamma0 γ : SL(2, ℤ)) (w11 z) =
      slDenom (γ : SL(2, ℤ)) z * (z : ℂ)⁻¹ := by
  have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
  have hden1 : slDenom (γ : SL(2, ℤ)) z ≠ 0 := slDenom_ne_zero_hecke _ z
  have hgz : (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ≠ 0 := coe_ne_zero_H _
  rw [sl_smul_coe_hecke, slDenom_eval_hecke, slDenom_eval_hecke, w11_coe]
  rw [slDenom_eval_hecke] at hden1
  have hnum_ne : ((γ : SL(2, ℤ)) 0 0 : ℂ) * (z : ℂ) + ((γ : SL(2, ℤ)) 0 1 : ℂ) ≠ 0 := by
    intro h0
    apply hgz
    rw [sl_smul_coe_hecke, h0, zero_div]
  have h10 : ((w11ConjGamma0 γ : SL(2, ℤ)) 1 0 : ℤ) = -11 * (γ : SL(2, ℤ)) 0 1 := rfl
  have h11 : ((w11ConjGamma0 γ : SL(2, ℤ)) 1 1 : ℤ) = (γ : SL(2, ℤ)) 0 0 := rfl
  rw [h10, h11]
  push_cast
  field_simp [hz, hden1, hnum_ne]
  ring

/-! ## Section 3: Analytic Power-Series Helpers and `M11Form` Sturm Bound -/

private lemma exists_qOf_eq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ∃ z : ℍ, qOf (z : ℂ) = q := by
  have him : 0 < (Complex.log q / (2 * Real.pi * Complex.I)).im := by
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq1
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have him_eq : (Complex.log q / (2 * Real.pi * Complex.I)).im = -Real.log ‖q‖ / (2 * Real.pi) := by
      rw [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv, Complex.mul_im]
      simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, zero_mul, add_zero, Complex.log_re]
      ring
    rw [him_eq]
    exact div_pos (neg_pos.mpr hlog_neg) hpi
  refine ⟨⟨Complex.log q / (2 * Real.pi * Complex.I), him⟩, ?_⟩
  dsimp [qOf]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hq0]

private lemma summable_of_hasSum_H {a : ℕ → ℂ} (hsum : ∀ z : ℍ, Summable (fun n : ℕ => a n * (qOf (z : ℂ)) ^ n)) :
    ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n) := by
  intro q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]
  · have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    obtain ⟨z, hz⟩ := exists_qOf_eq hq0 hq1
    rw [← hz]
    exact hsum z

private lemma summable_norm_of_ball {a : ℕ → ℂ}
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n))
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ => ‖a n * q ^ n‖) := by
  have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let s : ℝ := (‖q‖ + 1) / 2
  have hs_pos : 0 < s := by positivity
  have hq_lt_s : ‖q‖ < s := by dsimp [s]; linarith
  have hs_lt1 : s < 1 := by dsimp [s]; linarith
  have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact hs_lt1
  have ht : Tendsto (fun n : ℕ => ‖a n * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hsum (s : ℂ) hs_ball).tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let M : ℝ := max 1 (∑ k ∈ Finset.range N₀, ‖a k * (s : ℂ) ^ k‖)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd : ∀ n : ℕ, ‖a n‖ * s ^ n ≤ M := by
    intro n
    have hnorm : ‖a n * (s : ℂ) ^ n‖ = ‖a n‖ * s ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [← hnorm]
    by_cases hn : n < N₀
    · exact le_trans
        (Finset.single_le_sum (f := fun k => ‖a k * (s : ℂ) ^ k‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le.trans (le_max_left _ _)
  have hgeom : Summable (fun n : ℕ => M * (‖q‖ / s) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs_pos).mpr hq_lt_s)).mul_left M
  refine Summable.of_norm_bounded hgeom fun n => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  calc ‖a n‖ * ‖q‖ ^ n
      = (‖a n‖ * s ^ n) * (‖q‖ / s) ^ n := by
        rw [div_pow (‖q‖ : ℝ) s n, mul_assoc,
          mul_comm ((s : ℝ) ^ n) (‖q‖ ^ n / (s : ℝ) ^ n),
          div_mul_cancel₀ _ (pow_ne_zero n hs_pos.ne')]
    _ ≤ M * (‖q‖ / s) ^ n := mul_le_mul_of_nonneg_right (hbd n) (by positivity)

private lemma summable_ball_nat_mul {a : ℕ → ℂ}
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n)) :
    ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => (n : ℂ) * a n * q ^ n) := by
  intro q hq
  have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hq_le_r : ‖q‖ ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let s : ℝ := (r + 1) / 2
  have hs_pos : 0 < s := by positivity
  have hr_lt_s : r < s := by dsimp [s]; linarith
  have hs_lt1 : s < 1 := by dsimp [s]; linarith
  have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact hs_lt1
  have ht : Tendsto (fun n : ℕ => ‖a n * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hsum (s : ℂ) hs_ball).tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let M : ℝ := max 1 (∑ k ∈ Finset.range N₀, ‖a k * (s : ℂ) ^ k‖)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd : ∀ n : ℕ, ‖a n‖ * s ^ n ≤ M := by
    intro n
    have hnorm : ‖a n * (s : ℂ) ^ n‖ = ‖a n‖ * s ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [← hnorm]
    by_cases hn : n < N₀
    · exact le_trans
        (Finset.single_le_sum (f := fun k => ‖a k * (s : ℂ) ^ k‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le.trans (le_max_left _ _)
  let ρ : ℝ := r / s
  have hρ_pos : 0 < ρ := div_pos hr_pos hs_pos
  have hρ_lt : ρ < 1 := (div_lt_one hs_pos).mpr hr_lt_s
  let u : ℝ := (ρ + 1) / 2
  have hρ_lt_u : ρ < u := by dsimp [u]; linarith
  have hu_lt : u < 1 := by dsimp [u]; linarith
  let δ : ℝ := u / ρ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hρ_pos).mpr hρ_lt_u)
  have h1δ : 1 + δ = u / ρ := by dsimp [δ]; ring
  have hnat_mul : ∀ n : ℕ, (n : ℝ) * ρ ^ n ≤ (1 / δ) * u ^ n := by
    intro n
    have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
    have hbern' : (n : ℝ) * δ ≤ (u / ρ) ^ n := by rw [← h1δ]; linarith
    have hmul : (n : ℝ) * δ * ρ ^ n ≤ u ^ n := by
      have h2 : (u / ρ) ^ n * ρ ^ n = u ^ n := by
        rw [div_pow u ρ n, div_mul_cancel₀ _ (pow_ne_zero n hρ_pos.ne')]
      calc (n : ℝ) * δ * ρ ^ n ≤ (u / ρ) ^ n * ρ ^ n :=
          mul_le_mul_of_nonneg_right hbern' (pow_nonneg hρ_pos.le n)
        _ = u ^ n := h2
    calc (n : ℝ) * ρ ^ n
        = (1 / δ) * ((n : ℝ) * δ * ρ ^ n) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / δ) * u ^ n := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hu_sum : Summable (fun n : ℕ => (M / δ) * u ^ n) :=
    (summable_geometric_of_lt_one (by linarith) hu_lt).mul_left (M / δ)
  refine Summable.of_norm_bounded hu_sum fun n => ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have hqs : ‖q‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hq_le_r n
  calc (n : ℝ) * ‖a n‖ * ‖q‖ ^ n
      ≤ (n : ℝ) * ‖a n‖ * r ^ n :=
        mul_le_mul_of_nonneg_left hqs (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))
    _ = (‖a n‖ * s ^ n) * ((n : ℝ) * ρ ^ n) := by
        dsimp only [ρ]
        rw [div_pow (r : ℝ) s n,
          mul_assoc (‖a n‖) ((s : ℝ) ^ n) ((n : ℝ) * ((r : ℝ) ^ n / (s : ℝ) ^ n)),
          mul_left_comm ((s : ℝ) ^ n) (n : ℝ) ((r : ℝ) ^ n / (s : ℝ) ^ n),
          mul_comm ((s : ℝ) ^ n) ((r : ℝ) ^ n / (s : ℝ) ^ n),
          div_mul_cancel₀ _ (pow_ne_zero n hs_pos.ne')]
        ring
    _ ≤ M * ((1 / δ) * u ^ n) :=
        mul_le_mul (hbd n) (hnat_mul n) (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ_pos.le n)) hM_pos.le
    _ = (M / δ) * u ^ n := by ring

private lemma tsum_ball_tendstoUniformlyOn (a : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N q => ∑ n ∈ Finset.range N, a n * q ^ n)
      (fun q => ∑' n : ℕ, a n * q ^ n) atTop (Metric.ball (0 : ℂ) r) := by
  let s : ℝ := (r + 1) / 2
  have hs_pos : 0 < s := by positivity
  have hr_lt_s : r < s := by dsimp [s]; linarith
  have hs_lt1 : s < 1 := by dsimp [s]; linarith
  have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact hs_lt1
  have ht : Tendsto (fun n : ℕ => ‖a n * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hsum (s : ℂ) hs_ball).tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let M : ℝ := max 1 (∑ k ∈ Finset.range N₀, ‖a k * (s : ℂ) ^ k‖)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbd : ∀ n : ℕ, ‖a n‖ * s ^ n ≤ M := by
    intro n
    have hnorm : ‖a n * (s : ℂ) ^ n‖ = ‖a n‖ * s ^ n := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [← hnorm]
    by_cases hn : n < N₀
    · exact le_trans
        (Finset.single_le_sum (f := fun k => ‖a k * (s : ℂ) ^ k‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · have h1 := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le.trans (le_max_left _ _)
  let ρ : ℝ := r / s
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hr0.le hs_pos.le
  have hρ_lt : ρ < 1 := (div_lt_one hs_pos).mpr hr_lt_s
  let C : ℝ := M / (1 - ρ)
  have hC_pos : 0 < C := div_pos hM_pos (sub_pos.mpr hρ_lt)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hρ_tend : Tendsto (fun N : ℕ => C * ρ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul C
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hρ_tend ε hε
  filter_upwards [Filter.eventually_ge_atTop N₁] with N hN w hw
  have hNe := hN₁ N hN
  have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hw_ball1 : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hw_sum := hsum w hw_ball1
  have htail_eq : (∑' n : ℕ, a n * w ^ n) - ∑ n ∈ Finset.range N, a n * w ^ n =
      ∑' k : ℕ, a (k + N) * w ^ (k + N) := by
    have hsplit := hw_sum.sum_add_tsum_nat_add N
    linear_combination hsplit.symm
  rw [dist_eq_norm, htail_eq]
  have hgeom : Summable (fun k : ℕ => (M * ρ ^ N) * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left (M * ρ ^ N)
  have hnorm_le : ‖∑' k : ℕ, a (k + N) * w ^ (k + N)‖ ≤ ∑' k : ℕ, (M * ρ ^ N) * ρ ^ k := by
    refine (norm_tsum_le_tsum_norm (((summable_nat_add_iff N).mpr hw_sum).norm)).trans
      (hasSum_le (fun k => ?_) (((summable_nat_add_iff N).mpr hw_sum).norm).hasSum
        hgeom.hasSum)
    rw [norm_mul, norm_pow]
    have hws : (‖w‖ / s) ^ (k + N) ≤ ρ ^ (k + N) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw_lt.le hs_pos.le) (k + N)
    calc ‖a (k + N)‖ * ‖w‖ ^ (k + N)
        = ‖a (k + N)‖ * (s ^ (k + N) * (‖w‖ / s) ^ (k + N)) := by
          rw [div_pow (‖w‖ : ℝ) s (k + N),
            mul_comm (s ^ (k + N)) (‖w‖ ^ (k + N) / s ^ (k + N)),
            div_mul_cancel₀ (‖w‖ ^ (k + N)) (pow_ne_zero (k + N) hs_pos.ne')]
      _ = (‖a (k + N)‖ * s ^ (k + N)) * (‖w‖ / s) ^ (k + N) := by
          rw [mul_assoc]
      _ ≤ M * ρ ^ (k + N) := mul_le_mul (hbd (k + N)) hws (by positivity) hM_pos.le
      _ = (M * ρ ^ N) * ρ ^ k := by rw [pow_add]; ring
  have hsum_geom : (∑' k : ℕ, (M * ρ ^ N) * ρ ^ k) = C * ρ ^ N := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_nonneg hρ_lt]
    dsimp [C]; ring
  rw [hsum_geom] at hnorm_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le (pow_nonneg hρ_nonneg N))] at hNe
  exact hnorm_le.trans_lt hNe

private lemma tsum_ball_differentiableOn (a : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n)) :
    DifferentiableOn ℂ (fun q : ℂ => ∑' n : ℕ, a n * q ^ n) (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hq_mem : q ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hU := (tsum_ball_tendstoUniformlyOn a hsum hr0 hr1).tendstoLocallyUniformlyOn
  have hDiff : DifferentiableOn ℂ (fun q => ∑' n : ℕ, a n * q ^ n) (Metric.ball (0 : ℂ) r) :=
    hU.differentiableOn
      (Eventually.of_forall fun N => DifferentiableOn.fun_sum fun _ _ => by fun_prop)
      Metric.isOpen_ball
  exact (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hq_mem)).differentiableWithinAt

private lemma tsum_ball_deriv_eq (a : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n))
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun z : ℂ => ∑' n : ℕ, a n * z ^ n) q =
      ∑' k : ℕ, (k + 1 : ℂ) * a (k + 1) * q ^ k := by
  have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hq_mem : q ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hU := (tsum_ball_tendstoUniformlyOn a hsum hr0 hr1).tendstoLocallyUniformlyOn
  have hDiff : ∀ᶠ N in atTop,
      DifferentiableOn ℂ (fun z : ℂ => ∑ n ∈ Finset.range N, a n * z ^ n) (Metric.ball (0 : ℂ) r) :=
    Eventually.of_forall fun N => DifferentiableOn.fun_sum fun _ _ => by fun_prop
  have hd := (hU.deriv hDiff Metric.isOpen_ball).tendsto_at hq_mem
  have hd_val : ∀ N : ℕ,
      deriv (fun z : ℂ => ∑ n ∈ Finset.range (N + 1), a n * z ^ n) q =
        ∑ k ∈ Finset.range N, (k + 1 : ℂ) * a (k + 1) * q ^ k := by
    intro N
    have hhas : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.range (N + 1), a n * z ^ n)
        (∑ n ∈ Finset.range (N + 1), a n * ((n : ℂ) * q ^ (n - 1))) q := by
      simpa using HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n q).const_mul (a n)
    rw [hhas.deriv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hd_shift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (k + 1 : ℂ) * a (k + 1) * q ^ k)
      atTop (𝓝 (deriv (fun z : ℂ => ∑' n : ℕ, a n * z ^ n) q)) := by
    have hd1 := hd.comp (tendsto_add_atTop_nat 1)
    refine hd1.congr fun N => ?_
    exact hd_val N
  have hsum_d : Summable (fun k : ℕ => (k + 1 : ℂ) * a (k + 1) * q ^ k) := by
    have hmul := summable_ball_nat_mul hsum q hq
    have hmul1 := (summable_nat_add_iff 1).mpr hmul
    rcases eq_or_ne q 0 with rfl | hq0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · refine ((hmul1.mul_right q⁻¹)).congr fun k => ?_
      rw [pow_succ, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
      push_cast; ring
  exact tendsto_nhds_unique hd_shift hsum_d.hasSum.tendsto_sum_nat

private lemma tsum_qOf_differentiableOn (a : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n)) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, a n * (qOf w) ^ n) {w : ℂ | 0 < w.im} := by
  have hq : Differentiable ℂ qOf :=
    (differentiable_id.const_mul (2 * ↑Real.pi * Complex.I)).cexp
  intro w hw
  exact DifferentiableWithinAt.comp (f := qOf) (x := w)
    (s := {y : ℂ | 0 < y.im}) (t := Metric.ball 0 1)
    (tsum_ball_differentiableOn a hsum (qOf w) (qOf_mem_ball hw))
    hq.differentiableAt.differentiableWithinAt (fun y hy => qOf_mem_ball hy)

private lemma tsum_qOf_deriv_eq (a : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n))
    (z : ℍ) :
    deriv (fun w : ℂ => ∑' n : ℕ, a n * (qOf w) ^ n) (z : ℂ) =
      2 * Real.pi * Complex.I * ∑' n : ℕ, (n : ℂ) * a n * (qOf (z : ℂ)) ^ n := by
  have hq : HasDerivAt qOf (2 * Real.pi * Complex.I * qOf (z : ℂ)) (z : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ => (2 * ↑Real.pi * Complex.I) * w) (2 * ↑Real.pi * Complex.I) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * ↑Real.pi * Complex.I)
    rw [show (2 * ↑Real.pi * Complex.I * qOf (z : ℂ)) =
      qOf (z : ℂ) * (2 * ↑Real.pi * Complex.I) from mul_comm _ _]
    exact hlin.cexp
  have hF : HasDerivAt (fun q : ℂ => ∑' n : ℕ, a n * q ^ n)
      (deriv (fun q : ℂ => ∑' n : ℕ, a n * q ^ n) (qOf (z : ℂ))) (qOf (z : ℂ)) :=
    ((tsum_ball_differentiableOn a hsum).differentiableAt
      (Metric.isOpen_ball.mem_nhds (qOf_mem_ball z.im_pos))).hasDerivAt
  have hcomp := hF.comp (z : ℂ) hq
  change deriv ((fun q : ℂ => ∑' n : ℕ, a n * q ^ n) ∘ qOf) (z : ℂ) = _
  rw [hcomp.deriv, tsum_ball_deriv_eq a hsum (qOf_mem_ball z.im_pos)]
  have hsum_nat := summable_ball_nat_mul hsum (qOf (z : ℂ)) (qOf_mem_ball z.im_pos)
  rw [hsum_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * a (k + 1) * qOf (z : ℂ) ^ (k + 1)) =
      qOf (z : ℂ) * ∑' k : ℕ, (k + 1 : ℂ) * a (k + 1) * qOf (z : ℂ) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ]
    push_cast; ring
  rw [hshift]
  ring

private lemma series_tail_pow_bound (d : ℕ → ℂ) (m : ℕ)
    (hvan : ∀ n < m, d n = 0)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖d n‖ ≤ A * r ^ n) :
    ∃ Y₁ C₁ : ℝ, 0 < Y₁ ∧ 0 < C₁ ∧
      ∀ w : ℍ, Y₁ ≤ w.im → ‖∑' n : ℕ, d n * (qOf (w : ℂ)) ^ n‖ ≤ C₁ * ‖qOf (w : ℂ)‖ ^ m := by
  let R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Y₁ : ℝ := max 1 (Real.log (2 * R) / (2 * Real.pi) + 1)
  let C₁ : ℝ := 2 * A * R ^ m
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨Y₁, C₁, lt_of_lt_of_le one_pos (le_max_left _ _), hC₁_pos, fun w hw => ?_⟩
  have hw_log : Real.log (2 * R) / (2 * Real.pi) < w.im := by
    linarith [le_trans (le_max_right 1 _) hw]
  have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hq_le : R * ‖qOf (w : ℂ)‖ ≤ 1 / 2 := by
    rw [qOf_norm]
    have hmul : Real.log (2 * R) < 2 * Real.pi * w.im := (div_lt_iff₀' hpi).mp hw_log
    have him : (w : ℂ).im = w.im := rfl
    have hexp : Real.exp (-2 * Real.pi * w.im) < (2 * R)⁻¹ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * R), ← Real.exp_neg]
      apply Real.exp_lt_exp.mpr
      linarith
    have hle := mul_le_mul_of_nonneg_left hexp.le hR_pos.le
    calc R * Real.exp (-2 * Real.pi * (w : ℂ).im)
        ≤ R * (2 * R)⁻¹ := hle
      _ = 1 / 2 := by field_simp [hR_pos.ne']
  have hbdR : ∀ n : ℕ, ‖d n‖ ≤ A * R ^ n := fun n =>
    (hbd n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_max_left r 1) n) hA.le)
  have hsum_geom : Summable (fun j : ℕ => (A * R ^ m * ‖qOf (w : ℂ)‖ ^ m) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_two).mul_left _
  have hsum_d : Summable (fun n : ℕ => d n * (qOf (w : ℂ)) ^ n) := by
    refine Summable.of_norm_bounded ((summable_geometric_two).mul_left A) fun n => ?_
    rw [norm_mul, norm_pow]
    calc ‖d n‖ * ‖qOf (w : ℂ)‖ ^ n
        ≤ (A * R ^ n) * ‖qOf (w : ℂ)‖ ^ n := mul_le_mul_of_nonneg_right (hbdR n) (by positivity)
      _ = A * (R * ‖qOf (w : ℂ)‖) ^ n := by rw [mul_pow]; ring
      _ ≤ A * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le n) hA.le
  have hshift : (∑' n : ℕ, d n * (qOf (w : ℂ)) ^ n) =
      ∑' j : ℕ, d (j + m) * (qOf (w : ℂ)) ^ (j + m) := by
    rw [← hsum_d.sum_add_tsum_nat_add m]
    have h0 : ∑ i ∈ Finset.range m, d i * (qOf (w : ℂ)) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hvan i (Finset.mem_range.mp hi), zero_mul]
    rw [h0, zero_add]
  rw [hshift]
  have hnorm_sum : ‖∑' j : ℕ, d (j + m) * (qOf (w : ℂ)) ^ (j + m)‖ ≤
      ∑' j : ℕ, (A * R ^ m * ‖qOf (w : ℂ)‖ ^ m) * (1 / 2 : ℝ) ^ j := by
    refine (norm_tsum_le_tsum_norm (((summable_nat_add_iff m).mpr hsum_d).norm)).trans
      (hasSum_le (fun j => ?_) (((summable_nat_add_iff m).mpr hsum_d).norm).hasSum
        hsum_geom.hasSum)
    rw [norm_mul, norm_pow, pow_add]
    calc ‖d (j + m)‖ * (‖qOf (w : ℂ)‖ ^ j * ‖qOf (w : ℂ)‖ ^ m)
        ≤ (A * (R ^ j * R ^ m)) * (‖qOf (w : ℂ)‖ ^ j * ‖qOf (w : ℂ)‖ ^ m) := by
          rw [← pow_add R j m]
          exact mul_le_mul_of_nonneg_right (hbdR (j + m)) (by positivity)
      _ = (A * R ^ m * ‖qOf (w : ℂ)‖ ^ m) * (R * ‖qOf (w : ℂ)‖) ^ j := by rw [mul_pow]; ring
      _ ≤ (A * R ^ m * ‖qOf (w : ℂ)‖ ^ m) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le j) (by positivity)
  have hgeom_val : (∑' j : ℕ, (A * R ^ m * ‖qOf (w : ℂ)‖ ^ m) * (1 / 2 : ℝ) ^ j) =
      C₁ * ‖qOf (w : ℂ)‖ ^ m := by
    rw [tsum_mul_left, tsum_geometric_two]
    dsimp [C₁]; ring
  exact hnorm_sum.trans_eq hgeom_val

/-- Holomorphic modular forms of weight `2 * k` on `Γ₀(11)` with `q`-expansions at `∞` and `0`. -/
structure M11Form (k : ℕ) where
  toFun : ℍ → ℂ
  gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
    toFun ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ (2 * k) * toFun z
  coeff : ℕ → ℂ
  coeff_bound : ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ ∀ n : ℕ, ‖coeff n‖ ≤ A * r ^ n
  hasSum : ∀ z : ℍ, HasSum (fun n : ℕ => coeff n * (qOf (z : ℂ)) ^ n) (toFun z)
  w11_coeff : ℕ → ℂ
  w11_bound : ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ ∀ n : ℕ, ‖w11_coeff n‖ ≤ A * r ^ n
  w11_hasSum : ∀ z : ℍ,
    HasSum (fun n : ℕ => w11_coeff n * (qOf (z : ℂ)) ^ n)
      ((11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) * toFun (w11 z))

namespace M11Form

def toC {k : ℕ} (F : M11Form k) (w : ℂ) : ℂ :=
  ∑' n : ℕ, F.coeff n * (qOf w) ^ n

lemma toC_eq {k : ℕ} (F : M11Form k) (z : ℍ) : F.toC (z : ℂ) = F.toFun z :=
  (F.hasSum z).tsum_eq

lemma summable_ball {k : ℕ} (F : M11Form k) :
    ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => F.coeff n * q ^ n) :=
  summable_of_hasSum_H fun z => (F.hasSum z).summable

lemma w11_summable_ball {k : ℕ} (F : M11Form k) :
    ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => F.w11_coeff n * q ^ n) :=
  summable_of_hasSum_H fun z => (F.w11_hasSum z).summable

lemma diffOn {k : ℕ} (F : M11Form k) :
    DifferentiableOn ℂ F.toC {w : ℂ | 0 < w.im} :=
  tsum_qOf_differentiableOn F.coeff F.summable_ball

lemma deriv_toC {k : ℕ} (F : M11Form k) (z : ℍ) :
    deriv F.toC (z : ℂ) =
      2 * Real.pi * Complex.I * ∑' n : ℕ, (n : ℂ) * F.coeff n * (qOf (z : ℂ)) ^ n :=
  tsum_qOf_deriv_eq F.coeff F.summable_ball z

def fricke {k : ℕ} (F : M11Form k) : M11Form k where
  toFun z := (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) * F.toFun (w11 z)
  gamma0 γ z := by
    rw [w11_gamma0_smul, F.gamma0 (w11ConjGamma0 γ) (w11 z)]
    have hden := slDenom_w11ConjGamma0 γ z
    calc (11 : ℂ)⁻¹ ^ k * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)⁻¹ ^ (2 * k) *
          (slDenom (w11ConjGamma0 γ : SL(2, ℤ)) (w11 z) ^ (2 * k) * F.toFun (w11 z))
        = (11 : ℂ)⁻¹ ^ k *
            ((((γ : SL(2, ℤ)) • z : ℍ) : ℂ)⁻¹ *
              slDenom (w11ConjGamma0 γ : SL(2, ℤ)) (w11 z)) ^ (2 * k) * F.toFun (w11 z) := by
          rw [mul_pow]; ring
      _ = (11 : ℂ)⁻¹ ^ k * (slDenom (γ : SL(2, ℤ)) z * (z : ℂ)⁻¹) ^ (2 * k) * F.toFun (w11 z) := by
          rw [hden]
      _ = slDenom (γ : SL(2, ℤ)) z ^ (2 * k) *
            ((11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) * F.toFun (w11 z)) := by
          rw [mul_pow]; ring
  coeff := F.w11_coeff
  coeff_bound := F.w11_bound
  hasSum := F.w11_hasSum
  w11_coeff := F.coeff
  w11_bound := F.coeff_bound
  w11_hasSum z := by
    rw [w11_involutive]
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have hEq : (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) *
        ((11 : ℂ)⁻¹ ^ k * (w11 z : ℂ)⁻¹ ^ (2 * k) * F.toFun z) = F.toFun z := by
      rw [w11_coe]
      have hinv : (-1 / (11 * (z : ℂ)))⁻¹ = -11 * (z : ℂ) := by
        field_simp [h11, hz]
      have hprod : (11 : ℂ)⁻¹ * (z : ℂ)⁻¹ ^ 2 *
          ((11 : ℂ)⁻¹ * (-1 / (11 * (z : ℂ)))⁻¹ ^ 2) = 1 := by
        rw [hinv, mul_pow]
        field_simp [h11, hz]
      have hpow : (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) * ((11 : ℂ)⁻¹ ^ k *
          (-1 / (11 * (z : ℂ)))⁻¹ ^ (2 * k)) = 1 := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, hprod, one_pow]
      calc (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) *
            ((11 : ℂ)⁻¹ ^ k * (-1 / (11 * (z : ℂ)))⁻¹ ^ (2 * k) * F.toFun z)
          = ((11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) *
              ((11 : ℂ)⁻¹ ^ k * (-1 / (11 * (z : ℂ)))⁻¹ ^ (2 * k))) * F.toFun z := by
            ring
        _ = 1 * F.toFun z := by rw [hpow]
        _ = F.toFun z := one_mul _
    rw [hEq]
    exact F.hasSum z

instance {k : ℕ} : Zero (M11Form k) where
  zero :=
    { toFun := 0
      gamma0 := fun _ _ => by simp
      coeff := 0
      coeff_bound := ⟨1, 1, one_pos, one_pos, fun _ => by simp⟩
      hasSum := fun _ => by simpa using hasSum_zero
      w11_coeff := 0
      w11_bound := ⟨1, 1, one_pos, one_pos, fun _ => by simp⟩
      w11_hasSum := fun _ => by simpa using hasSum_zero }

instance {k : ℕ} : Add (M11Form k) where
  add F G :=
    { toFun := fun z => F.toFun z + G.toFun z
      gamma0 := fun γ z => by rw [F.gamma0, G.gamma0]; ring
      coeff := fun n => F.coeff n + G.coeff n
      coeff_bound := by
        obtain ⟨A₁, r₁, hA₁, hr₁, h₁⟩ := F.coeff_bound
        obtain ⟨A₂, r₂, hA₂, hr₂, h₂⟩ := G.coeff_bound
        refine ⟨A₁ + A₂, max r₁ r₂, by positivity, lt_of_lt_of_le hr₁ (le_max_left _ _), fun n => ?_⟩
        calc ‖F.coeff n + G.coeff n‖
            ≤ ‖F.coeff n‖ + ‖G.coeff n‖ := norm_add_le _ _
          _ ≤ A₁ * r₁ ^ n + A₂ * r₂ ^ n := add_le_add (h₁ n) (h₂ n)
          _ ≤ A₁ * (max r₁ r₂) ^ n + A₂ * (max r₁ r₂) ^ n :=
              add_le_add
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le (le_max_left _ _) n) hA₁.le)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂.le (le_max_right _ _) n) hA₂.le)
          _ = (A₁ + A₂) * (max r₁ r₂) ^ n := by ring
      hasSum := fun z => by
        simpa [add_mul] using (F.hasSum z).add (G.hasSum z)
      w11_coeff := fun n => F.w11_coeff n + G.w11_coeff n
      w11_bound := by
        obtain ⟨A₁, r₁, hA₁, hr₁, h₁⟩ := F.w11_bound
        obtain ⟨A₂, r₂, hA₂, hr₂, h₂⟩ := G.w11_bound
        refine ⟨A₁ + A₂, max r₁ r₂, by positivity, lt_of_lt_of_le hr₁ (le_max_left _ _), fun n => ?_⟩
        calc ‖F.w11_coeff n + G.w11_coeff n‖
            ≤ ‖F.w11_coeff n‖ + ‖G.w11_coeff n‖ := norm_add_le _ _
          _ ≤ A₁ * r₁ ^ n + A₂ * r₂ ^ n := add_le_add (h₁ n) (h₂ n)
          _ ≤ A₁ * (max r₁ r₂) ^ n + A₂ * (max r₁ r₂) ^ n :=
              add_le_add
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le (le_max_left _ _) n) hA₁.le)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂.le (le_max_right _ _) n) hA₂.le)
          _ = (A₁ + A₂) * (max r₁ r₂) ^ n := by ring
      w11_hasSum := fun z => by
        have h := (F.w11_hasSum z).add (G.w11_hasSum z)
        simpa [add_mul, mul_add] using h }

instance {k : ℕ} : SMul ℂ (M11Form k) where
  smul c F :=
    { toFun := fun z => c * F.toFun z
      gamma0 := fun γ z => by rw [F.gamma0]; ring
      coeff := fun n => c * F.coeff n
      coeff_bound := by
        obtain ⟨A, r, hA, hr, h⟩ := F.coeff_bound
        refine ⟨(‖c‖ + 1) * A, r, by positivity, hr, fun n => ?_⟩
        rw [norm_mul]
        calc ‖c‖ * ‖F.coeff n‖
            ≤ (‖c‖ + 1) * (A * r ^ n) :=
              mul_le_mul (by linarith) (h n) (norm_nonneg _) (by positivity)
          _ = ((‖c‖ + 1) * A) * r ^ n := by ring
      hasSum := fun z => by
        simpa [mul_assoc] using (F.hasSum z).mul_left c
      w11_coeff := fun n => c * F.w11_coeff n
      w11_bound := by
        obtain ⟨A, r, hA, hr, h⟩ := F.w11_bound
        refine ⟨(‖c‖ + 1) * A, r, by positivity, hr, fun n => ?_⟩
        rw [norm_mul]
        calc ‖c‖ * ‖F.w11_coeff n‖
            ≤ (‖c‖ + 1) * (A * r ^ n) :=
              mul_le_mul (by linarith) (h n) (norm_nonneg _) (by positivity)
          _ = ((‖c‖ + 1) * A) * r ^ n := by ring
      w11_hasSum := fun z => by
        simpa [mul_assoc, mul_left_comm] using (F.w11_hasSum z).mul_left c }

instance {k : ℕ} : Neg (M11Form k) where
  neg F := (-1 : ℂ) • F

instance {k : ℕ} : Sub (M11Form k) where
  sub F G := F + (-G)

private lemma cauchy_bound_aux {a b : ℕ → ℂ} {A₁ r₁ A₂ r₂ : ℝ}
    (hA₁ : 0 < A₁) (hr₁ : 0 < r₁) (h₁ : ∀ n, ‖a n‖ ≤ A₁ * r₁ ^ n)
    (hA₂ : 0 < A₂) (hr₂ : 0 < r₂) (h₂ : ∀ n, ‖b n‖ ≤ A₂ * r₂ ^ n) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
      ∀ n : ℕ, ‖∑ j ∈ Finset.range (n + 1), a j * b (n - j)‖ ≤ A * r ^ n := by
  let R := 2 * max r₁ r₂
  refine ⟨A₁ * A₂, R, by positivity, by positivity, fun n => ?_⟩
  have hle : ‖∑ j ∈ Finset.range (n + 1), a j * b (n - j)‖ ≤
      ∑ j ∈ Finset.range (n + 1), (A₁ * A₂) * (max r₁ r₂) ^ n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul]
    calc ‖a j‖ * ‖b (n - j)‖
        ≤ (A₁ * (max r₁ r₂) ^ j) * (A₂ * (max r₁ r₂) ^ (n - j)) :=
          mul_le_mul
            ((h₁ j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le (le_max_left _ _) j) hA₁.le))
            ((h₂ (n - j)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂.le (le_max_right _ _) (n - j)) hA₂.le))
            (norm_nonneg _) (by positivity)
      _ = (A₁ * A₂) * (max r₁ r₂) ^ n := by
          rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj_le]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hn2 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have him : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := ih
        push_cast at him ⊢
        rw [pow_succ']
        linarith
  calc ‖∑ j ∈ Finset.range (n + 1), a j * b (n - j)‖
      ≤ ((n + 1 : ℕ) : ℝ) * (A₁ * A₂ * (max r₁ r₂) ^ n) := hle
    _ ≤ (2 : ℝ) ^ n * (A₁ * A₂ * (max r₁ r₂) ^ n) :=
        mul_le_mul_of_nonneg_right (hn2 n) (by positivity)
    _ = (A₁ * A₂) * R ^ n := by dsimp [R]; rw [mul_pow]; ring

private lemma hasSum_cauchy_of_ball {a b : ℕ → ℂ} {sa sb : ℂ}
    (ha_ball : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => a n * q ^ n))
    (hb_ball : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => b n * q ^ n))
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (ha : HasSum (fun n : ℕ => a n * q ^ n) sa)
    (hb : HasSum (fun n : ℕ => b n * q ^ n) sb) :
    HasSum (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * q ^ n) (sa * sb) := by
  have ha_norm := summable_norm_of_ball ha_ball hq
  have hb_norm := summable_norm_of_ball hb_ball hq
  have htsum_eq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm
  rw [ha.tsum_eq, hb.tsum_eq] at htsum_eq
  have hsum_range : Summable (fun n : ℕ => (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * q ^ n) := by
    have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    let r : ℝ := (‖q‖ + 1) / 2
    let s : ℝ := (r + 1) / 2
    have hr_pos : 0 < r := by positivity
    have hs_pos : 0 < s := by positivity
    have hq_le_r : ‖q‖ ≤ r := by dsimp [r]; linarith
    have hr_lt_s : r < s := by dsimp [r, s]; linarith
    have hs_lt1 : s < 1 := by dsimp [r, s]; linarith
    have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact hs_lt1
    have getM : ∀ f : ℕ → ℂ, (∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n => f n * q ^ n)) →
        ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖f n‖ * s ^ n ≤ M := by
      intro f hf
      have ht : Tendsto (fun n : ℕ => ‖f n * (s : ℂ) ^ n‖) atTop (𝓝 0) :=
        by simpa using (hf (s : ℂ) hs_ball).tendsto_atTop_zero.norm
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
      refine ⟨max 1 (∑ k ∈ Finset.range N₀, ‖f k * (s : ℂ) ^ k‖),
        lt_of_lt_of_le one_pos (le_max_left _ _), fun n => ?_⟩
      have hnorm : ‖f n * (s : ℂ) ^ n‖ = ‖f n‖ * s ^ n := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      rw [← hnorm]
      by_cases hn : n < N₀
      · exact le_trans
          (Finset.single_le_sum (f := fun k => ‖f k * (s : ℂ) ^ k‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_range.mpr hn))
          (le_max_right _ _)
      · have h1 := hN₀ n (not_lt.mp hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.le.trans (le_max_left _ _)
    obtain ⟨M₁, hM₁, hbd₁⟩ := getM a ha_ball
    obtain ⟨M₂, hM₂, hbd₂⟩ := getM b hb_ball
    let ρ : ℝ := r / s
    have hρ_pos : 0 < ρ := div_pos hr_pos hs_pos
    have hρ_lt : ρ < 1 := (div_lt_one hs_pos).mpr hr_lt_s
    let u : ℝ := (ρ + 1) / 2
    have hρ_lt_u : ρ < u := by dsimp [u]; linarith
    have hu_lt : u < 1 := by dsimp [u]; linarith
    let δ : ℝ := u / ρ - 1
    have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hρ_pos).mpr hρ_lt_u)
    have h1δ : 1 + δ = u / ρ := by dsimp [δ]; ring
    have hu_sum : Summable (fun n : ℕ => (M₁ * M₂ * (u / (δ * ρ))) * u ^ n) :=
      (summable_geometric_of_lt_one (by linarith) hu_lt).mul_left _
    refine Summable.of_norm_bounded hu_sum fun n => ?_
    have hsum_le : ‖(∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * q ^ n‖ ≤
        ((n + 1 : ℕ) : ℝ) * (M₁ * M₂ * ρ ^ n) := by
      rw [norm_mul, norm_pow]
      have hs1 : ‖∑ j ∈ Finset.range (n + 1), a j * b (n - j)‖ ≤
          ∑ j ∈ Finset.range (n + 1), (M₁ * M₂) * s⁻¹ ^ n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul]
        have ha_j : ‖a j‖ ≤ M₁ * s⁻¹ ^ j := by
          have := mul_le_mul_of_nonneg_right (hbd₁ j) (pow_nonneg (inv_nonneg.mpr hs_pos.le) j)
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow, mul_one] at this
          exact this
        have hb_nj : ‖b (n - j)‖ ≤ M₂ * s⁻¹ ^ (n - j) := by
          have := mul_le_mul_of_nonneg_right (hbd₂ (n - j)) (pow_nonneg (inv_nonneg.mpr hs_pos.le) (n - j))
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow, mul_one] at this
          exact this
        calc ‖a j‖ * ‖b (n - j)‖
            ≤ (M₁ * s⁻¹ ^ j) * (M₂ * s⁻¹ ^ (n - j)) := mul_le_mul ha_j hb_nj (norm_nonneg _) (by positivity)
          _ = (M₁ * M₂) * s⁻¹ ^ n := by rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj_le]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs1
      have hqs : ‖q‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hq_le_r n
      calc ‖∑ j ∈ Finset.range (n + 1), a j * b (n - j)‖ * ‖q‖ ^ n
          ≤ (↑(n + 1) * (M₁ * M₂ * s⁻¹ ^ n)) * r ^ n :=
            mul_le_mul hs1 hqs (by positivity) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * (M₁ * M₂ * ρ ^ n) := by
            dsimp [ρ]; rw [div_eq_mul_inv, mul_pow]; ring
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (n + 1) :=
      one_add_mul_le_pow (by linarith) (n + 1)
    have hbern' : ((n + 1 : ℕ) : ℝ) * δ ≤ (u / ρ) ^ (n + 1) := by rw [← h1δ]; linarith
    have hmul := mul_le_mul_of_nonneg_right hbern' (pow_nonneg hρ_pos.le n)
    have hnp1 : ((n + 1 : ℕ) : ℝ) * ρ ^ n ≤ (u / (δ * ρ)) * u ^ n := by
      have hrhs : (u / ρ) ^ (n + 1) * ρ ^ n = (u / ρ) * u ^ n := by
        rw [pow_succ', div_pow, div_pow]
        field_simp [hρ_pos.ne']
      rw [hrhs] at hmul
      calc ((n + 1 : ℕ) : ℝ) * ρ ^ n
          = (((n + 1 : ℕ) : ℝ) * δ * ρ ^ n) / δ := by field_simp [hδ_pos.ne']
        _ ≤ ((u / ρ) * u ^ n) / δ := div_le_div_of_nonneg_right hmul hδ_pos.le
        _ = (u / (δ * ρ)) * u ^ n := by ring_nf
    calc ‖(∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * q ^ n‖
        ≤ ((n + 1 : ℕ) : ℝ) * (M₁ * M₂ * ρ ^ n) := hsum_le
      _ = (M₁ * M₂) * (((n + 1 : ℕ) : ℝ) * ρ ^ n) := by ring
      _ ≤ (M₁ * M₂) * ((u / (δ * ρ)) * u ^ n) :=
          mul_le_mul_of_nonneg_left hnp1 (by positivity)
      _ = (M₁ * M₂ * (u / (δ * ρ))) * u ^ n := by ring
  have htsum_congr :
      (∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), (a j * q ^ j) * (b (n - j) * q ^ (n - j))) =
        ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * q ^ n := by
    refine tsum_congr fun n => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (a j * q ^ j) * (b (n - j) * q ^ (n - j))
        = (a j * b (n - j)) * (q ^ j * q ^ (n - j)) := by ring
      _ = (a j * b (n - j)) * q ^ n := by rw [← pow_add, Nat.add_sub_of_le hj_le]
  rw [htsum_congr] at htsum_eq
  rw [htsum_eq]
  exact hsum_range.hasSum

def mul {k₁ k₂ : ℕ} (F : M11Form k₁) (G : M11Form k₂) : M11Form (k₁ + k₂) where
  toFun z := F.toFun z * G.toFun z
  gamma0 γ z := by
    rw [F.gamma0, G.gamma0, show 2 * (k₁ + k₂) = 2 * k₁ + 2 * k₂ from by ring, pow_add]
    ring
  coeff n := ∑ j ∈ Finset.range (n + 1), F.coeff j * G.coeff (n - j)
  coeff_bound := by
    obtain ⟨A₁, r₁, hA₁, hr₁, h₁⟩ := F.coeff_bound
    obtain ⟨A₂, r₂, hA₂, hr₂, h₂⟩ := G.coeff_bound
    exact cauchy_bound_aux hA₁ hr₁ h₁ hA₂ hr₂ h₂
  hasSum z :=
    hasSum_cauchy_of_ball F.summable_ball G.summable_ball (qOf_mem_ball z.im_pos)
      (F.hasSum z) (G.hasSum z)
  w11_coeff n := ∑ j ∈ Finset.range (n + 1), F.w11_coeff j * G.w11_coeff (n - j)
  w11_bound := by
    obtain ⟨A₁, r₁, hA₁, hr₁, h₁⟩ := F.w11_bound
    obtain ⟨A₂, r₂, hA₂, hr₂, h₂⟩ := G.w11_bound
    exact cauchy_bound_aux hA₁ hr₁ h₁ hA₂ hr₂ h₂
  w11_hasSum z := by
    have hprod := hasSum_cauchy_of_ball F.w11_summable_ball G.w11_summable_ball
      (qOf_mem_ball z.im_pos) (F.w11_hasSum z) (G.w11_hasSum z)
    have hv : (11 : ℂ)⁻¹ ^ k₁ * (z : ℂ)⁻¹ ^ (2 * k₁) * F.toFun (w11 z) *
        ((11 : ℂ)⁻¹ ^ k₂ * (z : ℂ)⁻¹ ^ (2 * k₂) * G.toFun (w11 z)) =
        (11 : ℂ)⁻¹ ^ (k₁ + k₂) * (z : ℂ)⁻¹ ^ (2 * (k₁ + k₂)) *
          (F.toFun (w11 z) * G.toFun (w11 z)) := by
      rw [show 2 * (k₁ + k₂) = 2 * k₁ + 2 * k₂ from by ring,
        pow_add ((11 : ℂ)⁻¹) k₁ k₂, pow_add ((z : ℂ)⁻¹) (2 * k₁) (2 * k₂)]
      ring
    rw [hv] at hprod
    exact hprod

instance {k : ℕ} : HMul (M11Form k) (M11Form k) (M11Form (k + k)) := ⟨mul⟩

def derivQ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * deriv f z

private lemma deriv_slMap_eq (γ : SL(2, ℤ)) (z : ℍ) :
    deriv (fun w : ℂ => (((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ)) /
        (((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))) (z : ℂ) =
      (slDenom γ z)⁻¹ ^ 2 := by
  have hden : slDenom γ z ≠ 0 := slDenom_ne_zero_hecke γ z
  rw [slDenom_eval_hecke] at hden ⊢
  have hnum : HasDerivAt (fun w : ℂ => ((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ))
      ((γ 0 0 : ℤ) : ℂ) (z : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => ((γ 0 0 : ℤ) : ℂ) * w) ((γ 0 0 : ℤ) : ℂ) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul ((γ 0 0 : ℤ) : ℂ)
    have h2 : HasDerivAt (fun _ : ℂ => ((γ 0 1 : ℤ) : ℂ)) 0 (z : ℂ) :=
      hasDerivAt_const (z : ℂ) _
    exact (h1.add h2).congr_deriv (add_zero _)
  have hden_d : HasDerivAt (fun w : ℂ => ((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))
      ((γ 1 0 : ℤ) : ℂ) (z : ℂ) := by
    have h3 : HasDerivAt (fun w : ℂ => ((γ 1 0 : ℤ) : ℂ) * w) ((γ 1 0 : ℤ) : ℂ) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul ((γ 1 0 : ℤ) : ℂ)
    have h4 : HasDerivAt (fun _ : ℂ => ((γ 1 1 : ℤ) : ℂ)) 0 (z : ℂ) :=
      hasDerivAt_const (z : ℂ) _
    exact (h3.add h4).congr_deriv (add_zero _)
  have hdiv := hnum.div hden_d hden
  show deriv ((fun w : ℂ => ((γ 0 0 : ℤ) : ℂ) * w + ((γ 0 1 : ℤ) : ℂ)) /
    (fun w : ℂ => ((γ 1 0 : ℤ) : ℂ) * w + ((γ 1 1 : ℤ) : ℂ))) (z : ℂ) = _
  rw [hdiv.deriv]
  have hdet : γ.1.det = 1 := γ.prop
  rw [Matrix.det_fin_two] at hdet
  have hdetC : ((γ 0 0 : ℤ) : ℂ) * ((γ 1 1 : ℤ) : ℂ) - ((γ 0 1 : ℤ) : ℂ) * ((γ 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast hdet
  field_simp [hden]
  linear_combination hdetC

private lemma deriv_toC_gamma0 {k : ℕ} (F : M11Form k) (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    deriv F.toC (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) =
      (2 * k : ℂ) * ((γ : SL(2, ℤ)) 1 0 : ℂ) * slDenom (γ : SL(2, ℤ)) z ^ (2 * k + 1) * F.toFun z +
        slDenom (γ : SL(2, ℤ)) z ^ (2 * k + 2) * deriv F.toC (z : ℂ) := by
  let g := (γ : SL(2, ℤ))
  let slMap : ℂ → ℂ := fun w => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))
  let denMap : ℂ → ℂ := fun w => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)
  have heq : ∀ w ∈ {u : ℂ | 0 < u.im}, F.toC (slMap w) = denMap w ^ (2 * k) * F.toC w := by
    intro w hw
    let hwH : ℍ := ⟨w, hw⟩
    have hsl : slMap w = ((g • hwH : ℍ) : ℂ) := (sl_smul_coe_hecke g hwH).symm
    have hden : denMap w = slDenom g hwH := (slDenom_eval_hecke g hwH).symm
    rw [hsl, hden, F.toC_eq (g • hwH), F.toC_eq hwH, F.gamma0 γ hwH]
  have hU : {u : ℂ | 0 < u.im} ∈ 𝓝 (z : ℂ) := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  have hEq_nhds : (fun w => F.toC (slMap w)) =ᶠ[𝓝 (z : ℂ)] (fun w => denMap w ^ (2 * k) * F.toC w) :=
    Filter.eventually_of_mem hU heq
  have hF_gz : HasDerivAt F.toC (deriv F.toC ((g • z : ℍ) : ℂ)) ((g • z : ℍ) : ℂ) :=
    (F.diffOn.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)).hasDerivAt
  have hsl_at : slMap (z : ℂ) = ((g • z : ℍ) : ℂ) := (sl_smul_coe_hecke g z).symm
  have hden_ne : slDenom g z ≠ 0 := slDenom_ne_zero_hecke g z
  have hden_val : denMap (z : ℂ) = slDenom g z := (slDenom_eval_hecke g z).symm
  have hsl_diff : HasDerivAt slMap ((slDenom g z)⁻¹ ^ 2) (z : ℂ) := by
    rw [← deriv_slMap_eq g z]
    refine (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_).hasDerivAt
    rwa [← slDenom_eval_hecke g z]
  have hLHS : HasDerivAt (fun w => F.toC (slMap w))
      (deriv F.toC ((g • z : ℍ) : ℂ) * (slDenom g z)⁻¹ ^ 2) (z : ℂ) := by
    rw [← hsl_at] at hF_gz
    have hcomp := hF_gz.comp (z : ℂ) hsl_diff
    exact hcomp.congr_deriv (by rw [hsl_at])
  have hden_d : HasDerivAt denMap ((g 1 0 : ℤ) : ℂ) (z : ℂ) := by
    simpa [denMap] using ((hasDerivAt_id (z : ℂ)).const_mul ((g 1 0 : ℤ) : ℂ)).add_const
      ((g 1 1 : ℤ) : ℂ)
  have hpow_d : HasDerivAt (fun w => denMap w ^ (2 * k))
      ((2 * k : ℕ) * denMap (z : ℂ) ^ (2 * k - 1) * ((g 1 0 : ℤ) : ℂ)) (z : ℂ) :=
    hden_d.pow (2 * k)
  have hF_z : HasDerivAt F.toC (deriv F.toC (z : ℂ)) (z : ℂ) :=
    (F.diffOn.differentiableAt hU).hasDerivAt
  have hRHS : HasDerivAt (fun w => denMap w ^ (2 * k) * F.toC w)
      (((2 * k : ℕ) * denMap (z : ℂ) ^ (2 * k - 1) * ((g 1 0 : ℤ) : ℂ)) * F.toC (z : ℂ) +
        denMap (z : ℂ) ^ (2 * k) * deriv F.toC (z : ℂ)) (z : ℂ) :=
    hpow_d.mul hF_z
  have heq_deriv := (hLHS.congr_of_eventuallyEq hEq_nhds.symm).deriv.symm.trans hRHS.deriv
  rw [hden_val, F.toC_eq z] at heq_deriv
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.zero_sub, pow_zero, one_mul, zero_add] at heq_deriv ⊢
    calc deriv F.toC ((g • z : ℍ) : ℂ)
        = (deriv F.toC ((g • z : ℍ) : ℂ) * (slDenom g z)⁻¹ ^ 2) * slDenom g z ^ 2 := by
            field_simp [hden_ne]
      _ = slDenom g z ^ 2 * deriv F.toC (z : ℂ) := by rw [heq_deriv]; ring
  · have hk1 : 1 ≤ 2 * k := by omega
    calc deriv F.toC ((g • z : ℍ) : ℂ)
        = (deriv F.toC ((g • z : ℍ) : ℂ) * (slDenom g z)⁻¹ ^ 2) * slDenom g z ^ 2 := by
            field_simp [hden_ne]
      _ = (((2 * k : ℕ) : ℂ) * slDenom g z ^ (2 * k - 1) * (g 1 0 : ℂ) * F.toFun z +
            slDenom g z ^ (2 * k) * deriv F.toC (z : ℂ)) * slDenom g z ^ 2 := by rw [heq_deriv]
      _ = (2 * k : ℂ) * (g 1 0 : ℂ) * (slDenom g z ^ (2 * k - 1) * slDenom g z ^ 2) * F.toFun z +
            slDenom g z ^ (2 * k + 2) * deriv F.toC (z : ℂ) := by push_cast; rw [pow_add]; ring
      _ = (2 * k : ℂ) * (g 1 0 : ℂ) * slDenom g z ^ (2 * k + 1) * F.toFun z +
            slDenom g z ^ (2 * k + 2) * deriv F.toC (z : ℂ) := by
          rw [← pow_add, show 2 * k - 1 + 2 = 2 * k + 1 from by omega]

private lemma deriv_toC_w11 {k : ℕ} (F : M11Form k) (z : ℍ) :
    deriv F.fricke.toC (z : ℂ) =
      -(2 * k : ℂ) * (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k + 1) * F.toFun (w11 z) +
        (11 : ℂ)⁻¹ ^ (k + 1) * (z : ℂ)⁻¹ ^ (2 * k + 2) * deriv F.toC (w11 z : ℂ) := by
  let wMap : ℂ → ℂ := fun w => -1 / (11 * w)
  have hU : {u : ℂ | 0 < u.im} ∈ 𝓝 (z : ℂ) := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  have heq : ∀ w ∈ {u : ℂ | 0 < u.im},
      F.fricke.toC w = (11 : ℂ)⁻¹ ^ k * w⁻¹ ^ (2 * k) * F.toC (wMap w) := by
    intro w hw
    let hwH : ℍ := ⟨w, hw⟩
    have hw11 : wMap w = (w11 hwH : ℂ) := (w11_coe hwH).symm
    rw [hw11, F.fricke.toC_eq hwH, F.toC_eq (w11 hwH)]
    rfl
  have hEq_nhds : F.fricke.toC =ᶠ[𝓝 (z : ℂ)] fun w => (11 : ℂ)⁻¹ ^ k * w⁻¹ ^ (2 * k) * F.toC (wMap w) :=
    Filter.eventually_of_mem hU heq
  have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
  have h11 : (11 : ℂ) ≠ 0 := by norm_num
  have hw_at : wMap (z : ℂ) = (w11 z : ℂ) := (w11_coe z).symm
  have hw_diff : HasDerivAt wMap (11⁻¹ * (z : ℂ)⁻¹ ^ 2) (z : ℂ) := by
    have hmul : HasDerivAt (fun w : ℂ => 11 * w) 11 (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (11 : ℂ)
    have hdiv := (hasDerivAt_const (z : ℂ) (-1 : ℂ)).div hmul (mul_ne_zero h11 hz)
    refine hdiv.congr_deriv ?_
    field_simp [h11, hz]
    ring
  have hF_w : HasDerivAt F.toC (deriv F.toC (w11 z : ℂ)) (w11 z : ℂ) :=
    (F.diffOn.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (w11 z).im_pos)).hasDerivAt
  have hFw_comp : HasDerivAt (fun w => F.toC (wMap w))
      (deriv F.toC (w11 z : ℂ) * (11⁻¹ * (z : ℂ)⁻¹ ^ 2)) (z : ℂ) := by
    rw [← hw_at] at hF_w
    have hcomp := hF_w.comp (z : ℂ) hw_diff
    exact hcomp.congr_deriv (by rw [hw_at])
  have hinv_d : HasDerivAt (fun w : ℂ => w⁻¹) (-(z : ℂ)⁻¹ ^ 2) (z : ℂ) := by
    simpa [sq] using hasDerivAt_inv hz
  have hpow_d : HasDerivAt (fun w : ℂ => (11 : ℂ)⁻¹ ^ k * w⁻¹ ^ (2 * k))
      ((11 : ℂ)⁻¹ ^ k * ((2 * k : ℕ) * (z : ℂ)⁻¹ ^ (2 * k - 1) * (-(z : ℂ)⁻¹ ^ 2))) (z : ℂ) :=
    (hinv_d.pow (2 * k)).const_mul _
  have hRHS := hpow_d.mul hFw_comp
  have hLHS : HasDerivAt F.fricke.toC (deriv F.fricke.toC (z : ℂ)) (z : ℂ) :=
    (F.fricke.diffOn.differentiableAt hU).hasDerivAt
  have heq_deriv := (hLHS.congr_of_eventuallyEq hEq_nhds.symm).deriv.symm.trans hRHS.deriv
  rw [hw_at, F.toC_eq (w11 z)] at heq_deriv
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul, zero_mul, neg_zero, zero_add] at heq_deriv ⊢
    rw [heq_deriv]; ring
  · have hk1 : 1 ≤ 2 * k := by omega
    rw [heq_deriv]
    have hpow1 : (z : ℂ)⁻¹ ^ (2 * k - 1) * (z : ℂ)⁻¹ ^ 2 = (z : ℂ)⁻¹ ^ (2 * k + 1) := by
      rw [← pow_add, show 2 * k - 1 + 2 = 2 * k + 1 from by omega]
    have hpow2 : (z : ℂ)⁻¹ ^ (2 * k) * (z : ℂ)⁻¹ ^ 2 = (z : ℂ)⁻¹ ^ (2 * k + 2) := by
      rw [← pow_add]
    have h11p : (11 : ℂ)⁻¹ ^ k * (11 : ℂ)⁻¹ = (11 : ℂ)⁻¹ ^ (k + 1) := by
      rw [pow_succ]
    push_cast
    calc (11 : ℂ)⁻¹ ^ k * ((2 * (k : ℂ)) * (z : ℂ)⁻¹ ^ (2 * k - 1) * -(z : ℂ)⁻¹ ^ 2) * F.toFun (w11 z) +
          (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k) * (deriv F.toC (w11 z : ℂ) * ((11 : ℂ)⁻¹ * (z : ℂ)⁻¹ ^ 2))
        = -(2 * (k : ℂ)) * (11 : ℂ)⁻¹ ^ k * ((z : ℂ)⁻¹ ^ (2 * k - 1) * (z : ℂ)⁻¹ ^ 2) * F.toFun (w11 z) +
            ((11 : ℂ)⁻¹ ^ k * (11 : ℂ)⁻¹) * ((z : ℂ)⁻¹ ^ (2 * k) * (z : ℂ)⁻¹ ^ 2) * deriv F.toC (w11 z : ℂ) := by ring
      _ = -(2 * (k : ℂ)) * (11 : ℂ)⁻¹ ^ k * (z : ℂ)⁻¹ ^ (2 * k + 1) * F.toFun (w11 z) +
            (11 : ℂ)⁻¹ ^ (k + 1) * (z : ℂ)⁻¹ ^ (2 * k + 2) * deriv F.toC (w11 z : ℂ) := by
          rw [hpow1, hpow2, h11p]

private lemma derivQ_bound_aux {a : ℕ → ℂ} {A r : ℝ}
    (hA : 0 < A) (hr : 0 < r) (h : ∀ n, ‖a n‖ ≤ A * r ^ n) :
    ∃ A' r' : ℝ, 0 < A' ∧ 0 < r' ∧ ∀ n : ℕ, ‖(n : ℂ) * a n‖ ≤ A' * r' ^ n := by
  refine ⟨A, 2 * r, hA, by positivity, fun n => ?_⟩
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih =>
        push_cast at ih ⊢
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
  rw [norm_mul, Complex.norm_natCast]
  calc (n : ℝ) * ‖a n‖ ≤ (2 : ℝ) ^ n * (A * r ^ n) :=
        mul_le_mul hn2 (h n) (norm_nonneg _) (by positivity)
    _ = A * (2 * r) ^ n := by rw [mul_pow]; ring

def rankinCohen {k₁ k₂ : ℕ} (F : M11Form k₁) (G : M11Form k₂) : M11Form (k₁ + k₂ + 1) where
  toFun z := (2 * k₁ : ℂ) * F.toFun z * derivQ G.toC (z : ℂ) -
    (2 * k₂ : ℂ) * derivQ F.toC (z : ℂ) * G.toFun z
  gamma0 γ z := by
    have hF := F.gamma0 γ z
    have hG := G.gamma0 γ z
    have hdF := deriv_toC_gamma0 F γ z
    have hdG := deriv_toC_gamma0 G γ z
    dsimp only [derivQ]
    rw [hF, hG, hdF, hdG]
    have hpow : 2 * (k₁ + k₂ + 1) = (2 * k₁ + 2 * k₂ + 2) := by ring
    rw [hpow]
    ring
  coeff n := ∑ j ∈ Finset.range (n + 1),
    ((2 * k₁ : ℂ) * F.coeff j * ((n - j : ℕ) : ℂ) * G.coeff (n - j) -
      (2 * k₂ : ℂ) * ((j : ℂ) * F.coeff j) * G.coeff (n - j))
  coeff_bound := by
    obtain ⟨AF, rF, hAF, hrF, hF⟩ := F.coeff_bound
    obtain ⟨AG, rG, hAG, hrG, hG⟩ := G.coeff_bound
    obtain ⟨AF', rF', hAF', hrF', hF'⟩ := derivQ_bound_aux hAF hrF hF
    obtain ⟨AG', rG', hAG', hrG', hG'⟩ := derivQ_bound_aux hAG hrG hG
    obtain ⟨A₁, R₁, hA₁, hR₁, hc₁⟩ := cauchy_bound_aux hAF hrF hF hAG' hrG' hG'
    obtain ⟨A₂, R₂, hA₂, hR₂, hc₂⟩ := cauchy_bound_aux hAF' hrF' hF' hAG hrG hG
    refine ⟨(2 * k₁ + 1) * A₁ + (2 * k₂ + 1) * A₂, max R₁ R₂, by positivity,
      lt_of_lt_of_le hR₁ (le_max_left _ _), fun n => ?_⟩
    have hsplit : (∑ j ∈ Finset.range (n + 1),
        ((2 * k₁ : ℂ) * F.coeff j * ((n - j : ℕ) : ℂ) * G.coeff (n - j) -
          (2 * k₂ : ℂ) * ((j : ℂ) * F.coeff j) * G.coeff (n - j))) =
        (2 * k₁ : ℂ) * (∑ j ∈ Finset.range (n + 1), F.coeff j * (((n - j : ℕ) : ℂ) * G.coeff (n - j))) -
        (2 * k₂ : ℂ) * (∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.coeff j) * G.coeff (n - j)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : ‖(2 * k₁ : ℂ) * ∑ j ∈ Finset.range (n + 1), F.coeff j * (((n - j : ℕ) : ℂ) * G.coeff (n - j))‖ ≤
        (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n := by
      rw [norm_mul, show ‖(2 * (k₁ : ℂ))‖ = (2 * k₁ : ℝ) by norm_cast]
      calc (2 * (k₁ : ℝ)) * ‖∑ j ∈ Finset.range (n + 1), F.coeff j * (((n - j : ℕ) : ℂ) * G.coeff (n - j))‖
          ≤ (2 * k₁ + 1) * (A₁ * R₁ ^ n) :=
            mul_le_mul (by linarith) (hc₁ n) (norm_nonneg _) (by positivity)
        _ ≤ (2 * k₁ + 1) * (A₁ * (max R₁ R₂) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁.le (le_max_left _ _) n) hA₁.le) (by positivity)
        _ = (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n := by ring
    have h2 : ‖(2 * k₂ : ℂ) * ∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.coeff j) * G.coeff (n - j)‖ ≤
        (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := by
      rw [norm_mul, show ‖(2 * (k₂ : ℂ))‖ = (2 * k₂ : ℝ) by norm_cast]
      calc (2 * (k₂ : ℝ)) * ‖∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.coeff j) * G.coeff (n - j)‖
          ≤ (2 * k₂ + 1) * (A₂ * R₂ ^ n) :=
            mul_le_mul (by linarith) (hc₂ n) (norm_nonneg _) (by positivity)
        _ ≤ (2 * k₂ + 1) * (A₂ * (max R₁ R₂) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂.le (le_max_right _ _) n) hA₂.le) (by positivity)
        _ = (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := by ring
    calc ‖_‖ ≤ _ := norm_sub_le _ _
      _ ≤ (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n + (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := add_le_add h1 h2
      _ = ((2 * k₁ + 1) * A₁ + (2 * k₂ + 1) * A₂) * (max R₁ R₂) ^ n := by ring
  hasSum z := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hDF : HasSum (fun n : ℕ => ((n : ℂ) * F.coeff n) * (qOf (z : ℂ)) ^ n) (derivQ F.toC (z : ℂ)) := by
      dsimp [derivQ]
      rw [F.deriv_toC z]
      have hsum := summable_ball_nat_mul F.summable_ball (qOf (z : ℂ)) (qOf_mem_ball z.im_pos)
      have hlim : 1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I *
          ∑' n : ℕ, (n : ℂ) * F.coeff n * qOf (z : ℂ) ^ n) =
          ∑' n : ℕ, ((n : ℂ) * F.coeff n) * qOf (z : ℂ) ^ n := by
        field_simp [h2pi]
        all_goals refine tsum_congr fun n => by ring
      rw [hlim]
      exact (hsum.congr fun n => by ring).hasSum
    have hDG : HasSum (fun n : ℕ => ((n : ℂ) * G.coeff n) * (qOf (z : ℂ)) ^ n) (derivQ G.toC (z : ℂ)) := by
      dsimp [derivQ]
      rw [G.deriv_toC z]
      have hsum := summable_ball_nat_mul G.summable_ball (qOf (z : ℂ)) (qOf_mem_ball z.im_pos)
      have hlim : 1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I *
          ∑' n : ℕ, (n : ℂ) * G.coeff n * qOf (z : ℂ) ^ n) =
          ∑' n : ℕ, ((n : ℂ) * G.coeff n) * qOf (z : ℂ) ^ n := by
        field_simp [h2pi]
        all_goals refine tsum_congr fun n => by ring
      rw [hlim]
      exact (hsum.congr fun n => by ring).hasSum
    have hc1 := hasSum_cauchy_of_ball F.summable_ball (summable_ball_nat_mul G.summable_ball)
      (qOf_mem_ball z.im_pos) (F.hasSum z) hDG
    have hc2 := hasSum_cauchy_of_ball (summable_ball_nat_mul F.summable_ball) G.summable_ball
      (qOf_mem_ball z.im_pos) hDF (G.hasSum z)
    have hsub := (hc1.mul_left (2 * k₁ : ℂ)).sub (hc2.mul_left (2 * k₂ : ℂ))
    rw [show ((2 * k₁ : ℂ) * F.toFun z * derivQ G.toC (z : ℂ) -
        (2 * k₂ : ℂ) * derivQ F.toC (z : ℂ) * G.toFun z : ℂ) =
      (2 * k₁ : ℂ) * (F.toFun z * derivQ G.toC (z : ℂ)) -
        (2 * k₂ : ℂ) * (derivQ F.toC (z : ℂ) * G.toFun z) from by ring]
    refine hsub.congr_fun fun n => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  w11_coeff n := ∑ j ∈ Finset.range (n + 1),
    ((2 * k₁ : ℂ) * F.w11_coeff j * ((n - j : ℕ) : ℂ) * G.w11_coeff (n - j) -
      (2 * k₂ : ℂ) * ((j : ℂ) * F.w11_coeff j) * G.w11_coeff (n - j))
  w11_bound := by
    obtain ⟨AF, rF, hAF, hrF, hF⟩ := F.w11_bound
    obtain ⟨AG, rG, hAG, hrG, hG⟩ := G.w11_bound
    obtain ⟨AF', rF', hAF', hrF', hF'⟩ := derivQ_bound_aux hAF hrF hF
    obtain ⟨AG', rG', hAG', hrG', hG'⟩ := derivQ_bound_aux hAG hrG hG
    obtain ⟨A₁, R₁, hA₁, hR₁, hc₁⟩ := cauchy_bound_aux hAF hrF hF hAG' hrG' hG'
    obtain ⟨A₂, R₂, hA₂, hR₂, hc₂⟩ := cauchy_bound_aux hAF' hrF' hF' hAG hrG hG
    refine ⟨(2 * k₁ + 1) * A₁ + (2 * k₂ + 1) * A₂, max R₁ R₂, by positivity,
      lt_of_lt_of_le hR₁ (le_max_left _ _), fun n => ?_⟩
    have hsplit : (∑ j ∈ Finset.range (n + 1),
        ((2 * k₁ : ℂ) * F.w11_coeff j * ((n - j : ℕ) : ℂ) * G.w11_coeff (n - j) -
          (2 * k₂ : ℂ) * ((j : ℂ) * F.w11_coeff j) * G.w11_coeff (n - j))) =
        (2 * k₁ : ℂ) * (∑ j ∈ Finset.range (n + 1), F.w11_coeff j * (((n - j : ℕ) : ℂ) * G.w11_coeff (n - j))) -
        (2 * k₂ : ℂ) * (∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.w11_coeff j) * G.w11_coeff (n - j)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have h1 : ‖(2 * k₁ : ℂ) * ∑ j ∈ Finset.range (n + 1), F.w11_coeff j * (((n - j : ℕ) : ℂ) * G.w11_coeff (n - j))‖ ≤
        (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n := by
      rw [norm_mul, show ‖(2 * (k₁ : ℂ))‖ = (2 * k₁ : ℝ) by norm_cast]
      calc (2 * (k₁ : ℝ)) * ‖∑ j ∈ Finset.range (n + 1), F.w11_coeff j * (((n - j : ℕ) : ℂ) * G.w11_coeff (n - j))‖
          ≤ (2 * k₁ + 1) * (A₁ * R₁ ^ n) :=
            mul_le_mul (by linarith) (hc₁ n) (norm_nonneg _) (by positivity)
        _ ≤ (2 * k₁ + 1) * (A₁ * (max R₁ R₂) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁.le (le_max_left _ _) n) hA₁.le) (by positivity)
        _ = (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n := by ring
    have h2 : ‖(2 * k₂ : ℂ) * ∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.w11_coeff j) * G.w11_coeff (n - j)‖ ≤
        (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := by
      rw [norm_mul, show ‖(2 * (k₂ : ℂ))‖ = (2 * k₂ : ℝ) by norm_cast]
      calc (2 * (k₂ : ℝ)) * ‖∑ j ∈ Finset.range (n + 1), ((j : ℂ) * F.w11_coeff j) * G.w11_coeff (n - j)‖
          ≤ (2 * k₂ + 1) * (A₂ * R₂ ^ n) :=
            mul_le_mul (by linarith) (hc₂ n) (norm_nonneg _) (by positivity)
        _ ≤ (2 * k₂ + 1) * (A₂ * (max R₁ R₂) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₂.le (le_max_right _ _) n) hA₂.le) (by positivity)
        _ = (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := by ring
    calc ‖_‖ ≤ _ := norm_sub_le _ _
      _ ≤ (2 * k₁ + 1) * A₁ * (max R₁ R₂) ^ n + (2 * k₂ + 1) * A₂ * (max R₁ R₂) ^ n := add_le_add h1 h2
      _ = ((2 * k₁ + 1) * A₁ + (2 * k₂ + 1) * A₂) * (max R₁ R₂) ^ n := by ring
  w11_hasSum z := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hDF : HasSum (fun n : ℕ => ((n : ℂ) * F.w11_coeff n) * (qOf (z : ℂ)) ^ n)
        (derivQ F.fricke.toC (z : ℂ)) := by
      dsimp [derivQ]
      rw [F.fricke.deriv_toC z]
      have hsum := summable_ball_nat_mul F.w11_summable_ball (qOf (z : ℂ)) (qOf_mem_ball z.im_pos)
      have hlim : 1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I *
          ∑' n : ℕ, (n : ℂ) * F.fricke.coeff n * qOf (z : ℂ) ^ n) =
          ∑' n : ℕ, ((n : ℂ) * F.fricke.coeff n) * qOf (z : ℂ) ^ n := by
        field_simp [h2pi]
        all_goals refine tsum_congr fun n => by ring
      rw [hlim]
      exact hsum.hasSum
    have hDG : HasSum (fun n : ℕ => ((n : ℂ) * G.w11_coeff n) * (qOf (z : ℂ)) ^ n)
        (derivQ G.fricke.toC (z : ℂ)) := by
      dsimp [derivQ]
      rw [G.fricke.deriv_toC z]
      have hsum := summable_ball_nat_mul G.w11_summable_ball (qOf (z : ℂ)) (qOf_mem_ball z.im_pos)
      have hlim : 1 / (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I *
          ∑' n : ℕ, (n : ℂ) * G.fricke.coeff n * qOf (z : ℂ) ^ n) =
          ∑' n : ℕ, ((n : ℂ) * G.fricke.coeff n) * qOf (z : ℂ) ^ n := by
        field_simp [h2pi]
        all_goals refine tsum_congr fun n => by ring
      rw [hlim]
      exact hsum.hasSum
    have hc1 := hasSum_cauchy_of_ball F.w11_summable_ball (summable_ball_nat_mul G.w11_summable_ball)
      (qOf_mem_ball z.im_pos) (F.w11_hasSum z) hDG
    have hc2 := hasSum_cauchy_of_ball (summable_ball_nat_mul F.w11_summable_ball) G.w11_summable_ball
      (qOf_mem_ball z.im_pos) hDF (G.w11_hasSum z)
    have hsub := (hc1.mul_left (2 * k₁ : ℂ)).sub (hc2.mul_left (2 * k₂ : ℂ))
    have hDFF : derivQ F.fricke.toC (z : ℂ) =
        1 / (2 * (Real.pi : ℂ) * Complex.I) *
            (-(2 * k₁ : ℂ) * (11 : ℂ)⁻¹ ^ k₁ * (z : ℂ)⁻¹ ^ (2 * k₁ + 1) * F.toFun (w11 z)) +
          (11 : ℂ)⁻¹ ^ (k₁ + 1) * (z : ℂ)⁻¹ ^ (2 * k₁ + 2) * derivQ F.toC (w11 z : ℂ) := by
      dsimp only [derivQ]
      rw [deriv_toC_w11 F z]
      ring
    have hDGF : derivQ G.fricke.toC (z : ℂ) =
        1 / (2 * (Real.pi : ℂ) * Complex.I) *
            (-(2 * k₂ : ℂ) * (11 : ℂ)⁻¹ ^ k₂ * (z : ℂ)⁻¹ ^ (2 * k₂ + 1) * G.toFun (w11 z)) +
          (11 : ℂ)⁻¹ ^ (k₂ + 1) * (z : ℂ)⁻¹ ^ (2 * k₂ + 2) * derivQ G.toC (w11 z : ℂ) := by
      dsimp only [derivQ]
      rw [deriv_toC_w11 G z]
      ring
    have hlim_eq :
        (2 * k₁ : ℂ) * ((11 : ℂ)⁻¹ ^ k₁ * (z : ℂ)⁻¹ ^ (2 * k₁) * F.toFun (w11 z) *
            derivQ G.fricke.toC (z : ℂ)) -
          (2 * k₂ : ℂ) * (derivQ F.fricke.toC (z : ℂ) *
            ((11 : ℂ)⁻¹ ^ k₂ * (z : ℂ)⁻¹ ^ (2 * k₂) * G.toFun (w11 z))) =
          (11 : ℂ)⁻¹ ^ (k₁ + k₂ + 1) * (z : ℂ)⁻¹ ^ (2 * (k₁ + k₂ + 1)) *
            ((2 * k₁ : ℂ) * F.toFun (w11 z) * derivQ G.toC (w11 z : ℂ) -
              (2 * k₂ : ℂ) * derivQ F.toC (w11 z : ℂ) * G.toFun (w11 z)) := by
      rw [hDGF, hDFF]
      rw [show (2 : ℕ) * (k₁ + k₂ + 1) = 2 * k₁ + 2 * k₂ + 2 from by ring]
      simp only [pow_add, pow_one, pow_two]
      ring
    rw [← hlim_eq]
    refine hsub.congr_fun fun n => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem eq_zero_of_coeff_vanish {k : ℕ} (F : M11Form k)
    (hvan : ∀ n ≤ 2 * k, F.coeff n = 0) :
    ∀ n : ℕ, F.coeff n = 0 := by
  let G : M11Form (k + k) := F.mul F.fricke
  have hG_van : ∀ n < 2 * k + 1, G.coeff n = 0 := by
    intro n hn
    dsimp [G, mul]
    exact Finset.sum_eq_zero fun j hj => by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hvan j (by omega), zero_mul]
  have hGw_van : ∀ n < 2 * k + 1, G.w11_coeff n = 0 := by
    intro n hn
    dsimp [G, mul, fricke]
    exact Finset.sum_eq_zero fun j hj => by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hvan (n - j) (by omega), mul_zero]
  obtain ⟨AG, rG, hAG, hrG, hbdG⟩ := G.coeff_bound
  obtain ⟨AGw, rGw, hAGw, hrGw, hbdGw⟩ := G.w11_bound
  obtain ⟨Y₁, C₁, hY₁, hC₁, hTail₁⟩ := series_tail_pow_bound G.coeff (2 * k + 1) hG_van hAG hrG hbdG
  obtain ⟨Y₂, C₂, hY₂, hC₂, hTail₂⟩ := series_tail_pow_bound G.w11_coeff (2 * k + 1) hGw_van hAGw hrGw hbdGw
  obtain ⟨Y₀, hY₀, hLow⟩ := f11C_norm_ge_half_qOf
  let h : ℂ → ℂ := fun w => G.toC w / f11C w ^ (2 * k)
  have hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im} :=
    G.diffOn.div (f11C_differentiableOn.pow (2 * k)) fun w hw => pow_ne_zero _ (f11C_ne_zero hw)
  have hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (w : ℍ),
      h (((γ : SL(2, ℤ)) • w : ℍ) : ℂ) = h (w : ℂ) := by
    intro γ w
    dsimp [h]
    rw [G.toC_eq, G.toC_eq, f11C_eq, f11C_eq]
    erw [G.gamma0 γ w, f11_Gamma0 γ w]
    rw [show 2 * (k + k) = 2 * (2 * k) from by ring]
    have hden_ne : slDenom (γ : SL(2, ℤ)) w ≠ 0 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) w
    have hf_ne : f11 w ≠ 0 := f11_ne_zero w
    rw [mul_pow, ← pow_mul, show 2 * (2 * k) = 2 * (2 * k) from rfl]
    field_simp [hden_ne, hf_ne]
  have hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h (w : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 2 ^ (2 * k + 1) * C₁
    have hK : 0 < K := by positivity
    let Y : ℝ := max Y₀ (max Y₁ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨Y, fun w hw => ?_⟩
    have hw0 : Y₀ ≤ w.im := le_trans (le_max_left _ _) hw
    have hw1 : Y₁ ≤ w.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw_exp : -Real.log (ε / K) / (2 * Real.pi) < w.im := by
      linarith [le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)]
    have hnum : ‖G.toFun w‖ ≤ C₁ * ‖qOf (w : ℂ)‖ ^ (2 * k + 1) := by
      rw [← G.toC_eq w]; exact hTail₁ w hw1
    have hden : ((1 / 2 : ℝ) * ‖qOf (w : ℂ)‖) ^ (2 * k) ≤ ‖f11 w‖ ^ (2 * k) := by
      have h1 := hLow w hw0
      rw [f11C_eq] at h1
      exact pow_le_pow_left₀ (by positivity) h1 (2 * k)
    have hq_pos : 0 < ‖qOf (w : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (w : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hw_exp
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    dsimp [h]
    rw [G.toC_eq, f11C_eq, norm_div, norm_pow]
    calc ‖G.toFun w‖ / ‖f11 w‖ ^ (2 * k)
        ≤ (C₁ * ‖qOf (w : ℂ)‖ ^ (2 * k + 1)) / ((1 / 2 : ℝ) * ‖qOf (w : ℂ)‖) ^ (2 * k) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 ^ (2 * k) * C₁ * ‖qOf (w : ℂ)‖ := by
          rw [mul_pow, pow_succ]
          field_simp [hq_pos.ne']
          rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 from by norm_num, one_pow]
      _ < 2 ^ (2 * k) * C₁ * (ε / K) := mul_lt_mul_of_pos_left hq_lt (by positivity)
      _ = ε / 2 := by dsimp [K]; rw [pow_succ]; field_simp [hC₁.ne']
      _ < ε := half_lt_self hε
  have hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h ((ModularGroup.S • w : ℍ) : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 2 ^ (2 * k + 1) * C₂
    have hK : 0 < K := by positivity
    let Y_u : ℝ := max Y₀ (max Y₂ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨11 * max Y_u 1, fun w hw => ?_⟩
    let u : ℍ := heckeDivPt 11 0 w
    have hu_im : u.im = w.im / 11 := by
      change (((w : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)).im = w.im / 11
      rw [Int.cast_zero, add_zero, Nat.cast_ofNat, div_eq_mul_inv,
        ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      change w.im * 11⁻¹ = w.im / 11
      ring
    have hu_ge : Y_u ≤ u.im := by rw [hu_im]; linarith [le_max_left Y_u 1]
    have hu0 : Y₀ ≤ u.im := le_trans (le_max_left _ _) hu_ge
    have hu2 : Y₂ ≤ u.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_ge)
    have hu_exp : -Real.log (ε / K) / (2 * Real.pi) < u.im := by
      linarith [le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_ge)]
    have hw_ne : (w : ℂ) ≠ 0 := coe_ne_zero_H w
    have hf11_ne : f11 u ≠ 0 := f11_ne_zero u
    have hS_eq : h ((ModularGroup.S • w : ℍ) : ℂ) = G.fricke.toFun u / f11 u ^ (2 * k) := by
      dsimp [h]
      rw [G.toC_eq, f11C_eq]
      show G.toFun (ModularGroup.S • w) / f11 (ModularGroup.S • w) ^ (2 * k) =
        (11 : ℂ)⁻¹ ^ (k + k) * (u : ℂ)⁻¹ ^ (2 * (k + k)) * G.toFun (w11 u) /
          f11 u ^ (2 * k)
      have hu_ne : (u : ℂ) ≠ 0 := coe_ne_zero_H u
      have h11 : (11 : ℂ) ≠ 0 := by norm_num
      have h11p : (11 : ℂ) ^ (k + k) ≠ 0 := pow_ne_zero _ h11
      have hup : (u : ℂ) ^ (2 * (k + k)) ≠ 0 := pow_ne_zero _ hu_ne
      have hX : (11 : ℂ) ^ (k + k) * (11 : ℂ)⁻¹ ^ (k + k) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h11, one_pow]
      have hY : (u : ℂ) ^ (2 * (k + k)) * (u : ℂ)⁻¹ ^ (2 * (k + k)) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow]
      have hSG : G.toFun (w11 u) =
          11 ^ (2 * k) * (u : ℂ) ^ (4 * k) *
            ((11 : ℂ)⁻¹ ^ (k + k) * (u : ℂ)⁻¹ ^ (2 * (k + k)) * G.toFun (w11 u)) := by
        rw [show 2 * k = k + k from by ring, show 4 * k = 2 * (k + k) from by ring]
        rw [mul_assoc]
        rw [mul_assoc ((11 : ℂ)⁻¹ ^ (k + k)) ((u : ℂ)⁻¹ ^ (2 * (k + k)))
          (G.toFun (w11 u))]
        rw [← mul_assoc ((u : ℂ) ^ (2 * (k + k))) ((11 : ℂ)⁻¹ ^ (k + k))
          ((u : ℂ)⁻¹ ^ (2 * (k + k)) * G.toFun (w11 u))]
        rw [mul_mul_mul_comm ((u : ℂ) ^ (2 * (k + k))) ((11 : ℂ)⁻¹ ^ (k + k))
          ((u : ℂ)⁻¹ ^ (2 * (k + k))) (G.toFun (w11 u))]
        rw [hY, one_mul, ← mul_assoc ((11 : ℂ) ^ (k + k)) ((11 : ℂ)⁻¹ ^ (k + k))
          (G.toFun (w11 u)), hX, one_mul]
      have hSf : f11 (w11 u) = -(11 : ℂ) * (u : ℂ) ^ 2 * f11 u := by
        rw [show w11 u = ModularGroup.S • w from (S_smul_eq_w11_heckeDivPt w).symm]
        have hfS : f11 (ModularGroup.S • w) =
            -(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 (heckeDivPt 11 0 w) := by
          have h := f11_S w
          simpa [heckeDivPt] using h
        rw [hfS]
        have hu_coe : (u : ℂ) = (w : ℂ) / 11 := by
          change ((w : ℂ) + (0 : ℤ)) / ((11 : ℕ) : ℂ) = (w : ℂ) / 11
          norm_num
        change -(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 u = -(11 : ℂ) * (u : ℂ) ^ 2 * f11 u
        rw [hu_coe]
        ring
      erw [S_smul_eq_w11_heckeDivPt w]
      conv_lhs => rw [hSG]
      rw [hSf]
      have hneg1 : (-(11 : ℂ) * (u : ℂ) ^ 2 * f11 u) ^ (2 * k) =
          11 ^ (2 * k) * (u : ℂ) ^ (4 * k) * f11 u ^ (2 * k) := by
        rw [mul_pow, mul_pow, Even.neg_pow (even_two_mul k), ← pow_mul,
          show 2 * (2 * k) = 4 * k from by ring]
      rw [hneg1]
      have h11p2 : (11 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ h11
      have hup2 : (u : ℂ) ^ (4 * k) ≠ 0 := pow_ne_zero _ hu_ne
      have hfp : f11 u ^ (2 * k) ≠ 0 := pow_ne_zero _ hf11_ne
      field_simp [h11p, hup, h11p2, hup2, hfp]
    rw [hS_eq, norm_div, norm_pow]
    have hnum : ‖G.fricke.toFun u‖ ≤ C₂ * ‖qOf (u : ℂ)‖ ^ (2 * k + 1) := by
      have h := hTail₂ u hu2
      rwa [(G.w11_hasSum u).tsum_eq] at h
    have hden : ((1 / 2 : ℝ) * ‖qOf (u : ℂ)‖) ^ (2 * k) ≤ ‖f11 u‖ ^ (2 * k) := by
      have h1 := hLow u hu0
      rw [f11C_eq] at h1
      exact pow_le_pow_left₀ (by positivity) h1 (2 * k)
    have hq_pos : 0 < ‖qOf (u : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (u : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hu_exp
      have him : (u : ℂ).im = u.im := rfl
      rw [him]; linarith
    calc ‖G.fricke.toFun u‖ / ‖f11 u‖ ^ (2 * k)
        ≤ (C₂ * ‖qOf (u : ℂ)‖ ^ (2 * k + 1)) / ((1 / 2 : ℝ) * ‖qOf (u : ℂ)‖) ^ (2 * k) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 ^ (2 * k) * C₂ * ‖qOf (u : ℂ)‖ := by
          rw [mul_pow, pow_succ]
          field_simp [hq_pos.ne']
          rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 from by norm_num, one_pow]
      _ < 2 ^ (2 * k) * C₂ * (ε / K) := mul_lt_mul_of_pos_left hq_lt (by positivity)
      _ = ε / 2 := by dsimp [K]; rw [pow_succ]; field_simp [hC₂.ne']
      _ < ε := half_lt_self hε
  have hG_zero : ∀ z : ℍ, G.toFun z = 0 := by
    intro z
    have hz := gamma0_11_cusp_vanishing_zero h hd hinv hinf hzero z
    dsimp [h] at hz
    rw [G.toC_eq, f11C_eq] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (f11_ne_zero z))
  have hF_zero : ∀ z : ℍ, F.toFun z = 0 := by
    intro z
    by_contra hnz
    let f₂ : ℂ → ℂ := fun w => F.toC (-1 / (11 * w))
    have hf₂_eq : ∀ w : ℍ, f₂ (w : ℂ) = F.toFun (w11 w) := by
      intro w
      dsimp [f₂]
      rw [← w11_coe w, F.toC_eq]
    have hwMap_mem : ∀ w ∈ {u : ℂ | 0 < u.im}, -1 / (11 * w) ∈ {u : ℂ | 0 < u.im} := by
      intro w hw
      have hcoe : (-1 / (11 * w) : ℂ) = ((w11 ⟨w, hw⟩ : ℍ) : ℂ) := (w11_coe ⟨w, hw⟩).symm
      dsimp only [Set.mem_setOf_eq]
      rw [hcoe]
      exact (w11 ⟨w, hw⟩).im_pos
    have hwMap_diff : DifferentiableOn ℂ (fun w : ℂ => -1 / (11 * w)) {u : ℂ | 0 < u.im} := by
      intro w hw
      have hw0 : w ≠ 0 := by
        intro h0
        subst h0
        simpa using hw
      exact ((differentiableAt_const _).div ((differentiableAt_id.const_mul 11))
        (mul_ne_zero (by norm_num) hw0)).differentiableWithinAt
    have hf₂_diff : DifferentiableOn ℂ f₂ {u : ℂ | 0 < u.im} :=
      F.diffOn.comp hwMap_diff hwMap_mem
    have hprod_zero : ∀ w ∈ {u : ℂ | 0 < u.im}, F.toC w * f₂ w = 0 := by
      intro w hw
      let wH : ℍ := ⟨w, hw⟩
      rw [F.toC_eq wH, hf₂_eq wH]
      have hG := hG_zero wH
      dsimp [G, mul, fricke] at hG
      have h11 : (11 : ℂ)⁻¹ ^ k ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
      have hw0 : (wH : ℂ)⁻¹ ^ (2 * k) ≠ 0 := pow_ne_zero _ (inv_ne_zero (coe_ne_zero_H wH))
      rcases mul_eq_zero.mp hG with h1 | h2
      · rw [h1, zero_mul]
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact absurd h3 (mul_ne_zero h11 hw0)
        · rw [h4, mul_zero]
    have hf₁_cont : ContinuousAt F.toC (z : ℂ) :=
      F.diffOn.continuousOn.continuousAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have hf₁_ne : F.toC (z : ℂ) ≠ 0 := by rwa [F.toC_eq z]
    have hnhds_ne : ∀ᶠ w in 𝓝 (z : ℂ), F.toC w ≠ 0 := hf₁_cont.eventually_ne hf₁_ne
    have hnhds_U : {u : ℂ | 0 < u.im} ∈ 𝓝 (z : ℂ) := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
    have hf₂_ev0 : f₂ =ᶠ[𝓝 (z : ℂ)] 0 := by
      filter_upwards [hnhds_ne, hnhds_U] with w hne hwU
      exact (mul_eq_zero.mp (hprod_zero w hwU)).resolve_left hne
    have hPre : IsPreconnected {u : ℂ | 0 < u.im} := (convex_halfSpace_im_gt 0).isPreconnected
    have hf₂_an : AnalyticOnNhd ℂ f₂ {u : ℂ | 0 < u.im} :=
      hf₂_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hf₂_zero : Set.EqOn f₂ 0 {u : ℂ | 0 < u.im} :=
      hf₂_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hPre z.im_pos hf₂_ev0
    have h_at_w11 : f₂ (w11 z : ℂ) = 0 := hf₂_zero (w11 z).im_pos
    rw [hf₂_eq (w11 z), w11_involutive] at h_at_w11
    exact hnz h_at_w11
  have hF0 : F.coeff 0 = 0 := by
    let d₀ : ℕ → ℂ := fun n => if n = 0 then 0 else F.coeff n
    obtain ⟨A, r, hA, hr, hbd⟩ := F.coeff_bound
    have hbd₀ : ∀ n, ‖d₀ n‖ ≤ A * r ^ n := fun n => by
      by_cases hn : n = 0
      · simp [d₀, hn]; positivity
      · simpa [d₀, hn] using hbd n
    obtain ⟨Y₀, C₀, hY₀, hC₀, hTail₀⟩ := series_tail_pow_bound d₀ 1 (fun n hn => by
      have : n = 0 := by omega
      simp [d₀, this]) hA hr hbd₀
    have hsum_tail : ∀ w : ℍ, F.coeff 0 + ∑' n : ℕ, d₀ n * (qOf (w : ℂ)) ^ n = 0 := by
      intro w
      have hw := F.hasSum w
      have hsub := hw.summable.tsum_eq_zero_add
      have hsum_d : (∑' n : ℕ, d₀ n * (qOf (w : ℂ)) ^ n) = ∑' n : ℕ, F.coeff (n + 1) * (qOf (w : ℂ)) ^ (n + 1) := by
        have hsum0 : Summable (fun n : ℕ => d₀ n * (qOf (w : ℂ)) ^ n) := by
          refine hw.summable.congr_cofinite ?_
          rw [Nat.cofinite_eq_atTop]
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          simp [d₀, show n ≠ 0 by omega]
        rw [hsum0.tsum_eq_zero_add]
        simp only [d₀, ↓reduceIte, zero_mul, zero_add]
        refine tsum_congr fun n => by simp [d₀]
      rw [hsum_d]
      have hjoin : F.coeff 0 + ∑' n : ℕ, F.coeff (n + 1) * (qOf (w : ℂ)) ^ (n + 1)
          = ∑' n : ℕ, F.coeff n * (qOf (w : ℂ)) ^ n := by
        rw [hsub, pow_zero, mul_one]
      rw [hjoin, hw.tsum_eq, hF_zero w]
    by_contra h0
    let Y := max Y₀ (-Real.log (‖F.coeff 0‖ / (2 * C₀)) / (2 * Real.pi) + 1)
    let w : ℍ := ⟨Complex.I * (Y : ℂ), by
      have hYpos : 0 < Y := lt_of_lt_of_le hY₀ (le_max_left _ _)
      simp; positivity⟩
    have hw_im : w.im = Y := by simp [w]
    have hw_ge : Y₀ ≤ w.im := by rw [hw_im]; exact le_max_left _ _
    have hnorm : ‖F.coeff 0‖ ≤ C₀ * ‖qOf (w : ℂ)‖ := by
      have heq : F.coeff 0 = -(∑' n : ℕ, d₀ n * (qOf (w : ℂ)) ^ n) := by
        linear_combination hsum_tail w
      rw [heq, norm_neg]
      simpa using hTail₀ w hw_ge
    have hq_lt : ‖qOf (w : ℂ)‖ < ‖F.coeff 0‖ / (2 * C₀) := by
      rw [qOf_norm, ← Real.exp_log (div_pos (norm_pos_iff.mpr h0) (by positivity))]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hw_log : -Real.log (‖F.coeff 0‖ / (2 * C₀)) / (2 * Real.pi) < w.im := by
        rw [hw_im]; linarith [le_max_right Y₀ (-Real.log (‖F.coeff 0‖ / (2 * C₀)) / (2 * Real.pi) + 1)]
      have hmul := (div_lt_iff₀' hpi).mp hw_log
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    have hlt : C₀ * ‖qOf (w : ℂ)‖ < ‖F.coeff 0‖ / 2 := by
      calc C₀ * ‖qOf (w : ℂ)‖ < C₀ * (‖F.coeff 0‖ / (2 * C₀)) := mul_lt_mul_of_pos_left hq_lt hC₀
        _ = ‖F.coeff 0‖ / 2 := by field_simp [hC₀.ne']
    linarith [norm_pos_iff.mpr h0]
  obtain ⟨A, r, hA, hr, hbd⟩ := F.coeff_bound
  let R : ℝ := max r 2
  have hR_gt : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_right r 2)
  let d : ℕ → ℂ := fun n => F.coeff n * ((1 / (R : ℂ)) ^ n)
  have hd_sum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ => d n * q ^ n) := by
    intro q hq
    have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hqR : q / (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact (div_lt_one (by positivity)).mpr (lt_trans hq1 hR_gt)
    refine (F.summable_ball (q / (R : ℂ)) hqR).congr fun n => ?_
    dsimp [d]; simp only [div_pow, one_pow]; ring
  have hd_zero : ∀ q ∈ Metric.ball (0 : ℂ) 1, ∑' n : ℕ, d n * q ^ n = 0 := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · have hsum0 := hd_sum 0 hq
      rw [hsum0.tsum_eq_zero_add]
      have htail : (∑' n : ℕ, d (n + 1) * (0 : ℂ) ^ (n + 1)) = 0 := by
        simp [zero_pow (Nat.succ_ne_zero _)]
      rw [htail, add_zero]
      simp [d, hF0]
    · have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
      have hqR0 : q / (R : ℂ) ≠ 0 := div_ne_zero hq0 (by exact_mod_cast (by positivity : (0 : ℝ) < R).ne')
      have hqR1 : ‖q / (R : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (div_lt_one (by positivity)).mpr (lt_trans hq1 hR_gt)
      obtain ⟨z, hz⟩ := exists_qOf_eq hqR0 hqR1
      have heq : (fun n : ℕ => d n * q ^ n) = fun n : ℕ => F.coeff n * (qOf (z : ℂ)) ^ n := by
        funext n
        rw [hz]
        dsimp [d]
        simp only [div_pow, one_pow]; ring
      rw [heq, (F.hasSum z).tsum_eq, hF_zero z]
  have hd_all0 := eq_zero_of_tsum_ball_eq_zero d hd_sum hd_zero
  intro n
  have hdn := hd_all0 n
  dsimp [d] at hdn
  have hpow : ((1 / (R : ℂ)) ^ n) ≠ 0 :=
    pow_ne_zero n (div_ne_zero one_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < R).ne'))
  exact (mul_eq_zero.mp hdn).resolve_right hpow

end M11Form

/-! ## Section 4: Base Generators `f11Form`, `E4Form`, `E4_11Form`, `E2_11Form` -/

private lemma hasSum_pnat_const_add {c₀ : ℂ} {a : ℕ → ℂ} (ha0 : a 0 = c₀)
    {q S : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1)
    (hsum : Summable (fun n : ℕ => a n * q ^ n))
    (hpnat : HasSum (fun n : ℕ+ => a (n : ℕ) * q ^ (n : ℕ)) S) :
    HasSum (fun n : ℕ => a n * q ^ n) (c₀ + S) := by
  have hshift : HasSum (fun k : ℕ => a (k + 1) * q ^ (k + 1)) S := by
    change HasSum ((fun n : ℕ+ => a (n : ℕ) * q ^ (n : ℕ)) ∘ Equiv.pnatEquivNat.symm) S
    exact (Equiv.pnatEquivNat.symm.hasSum_iff).mpr hpnat
  have h1 := hsum.tsum_eq_zero_add
  rw [ha0, pow_zero, mul_one] at h1
  rw [hshift.tsum_eq] at h1
  exact hsum.hasSum_iff.mpr h1

def f11Form : M11Form 1 where
  toFun := f11
  gamma0 γ z := f11_Gamma0 γ z
  coeff n := (c11 n : ℂ)
  coeff_bound := by
    obtain ⟨B, hB, hbd⟩ := c11_exp_bound
    exact ⟨B, 2, hB, by norm_num, hbd⟩
  hasSum z := by
    have h := f11_hasSum z
    refine h.congr_fun fun n => ?_
    unfold Function.Periodic.qParam qOf
    simp
  w11_coeff n := -(c11 n : ℂ)
  w11_bound := by
    obtain ⟨B, hB, hbd⟩ := c11_exp_bound
    exact ⟨B, 2, hB, by norm_num, fun n => by simpa using hbd n⟩
  w11_hasSum z := by
    have hfS : f11 (w11 z) = -(11 : ℂ) * (z : ℂ) ^ 2 * f11 z := by
      have h := f11_S (mul11 z)
      have hdiv : heckeDivPt 11 0 (mul11 z) = z := by
        apply UpperHalfPlane.ext
        change (((11 * (z : ℂ)) + (0 : ℤ)) / ((11 : ℕ) : ℂ)) = (z : ℂ)
        norm_num
      change f11 (ModularGroup.S • mul11 z) = _ at h
      have h2 : f11 (ModularGroup.S • mul11 z)
          = -(1 / 11 : ℂ) * ((mul11 z : ℂ)) ^ 2 * f11 (heckeDivPt 11 0 (mul11 z)) := by
        simpa [heckeDivPt] using h
      show f11 (ModularGroup.S • mul11 z) = -(11 : ℂ) * (z : ℂ) ^ 2 * f11 z
      rw [h2, mul11_coe, hdiv]
      ring
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have hEq : (11 : ℂ)⁻¹ ^ 1 * (z : ℂ)⁻¹ ^ (2 * 1) * f11 (w11 z) = -f11 z := by
      rw [hfS]
      field_simp [h11, hz]
      have hzc : (z : ℂ) ^ 2 * (1 / (z : ℂ)) ^ (2 * 1) = 1 := by
        rw [div_pow, show (2 * 1 : ℕ) = 2 from by ring, one_pow, one_div,
          mul_inv_cancel₀ (pow_ne_zero 2 hz)]
      rw [hzc, one_mul]
    rw [hEq]
    refine (f11_hasSum z).neg.congr_fun (fun n => ?_)
    simp [qOf, Function.Periodic.qParam]

private def E4MF : ModularForm Γ(1) 4 :=
  ModularForm.E (by decide : (3 : ℕ) ≤ 4)

private lemma E4MF_gamma (γ : SL(2, ℤ)) (z : ℍ) :
    E4MF (γ • z) = slDenom γ z ^ 4 * E4MF z := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ) ∈
      Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 1) :=
    Subgroup.mem_map.mpr ⟨γ, CongruenceSubgroup.mem_Gamma_one γ, rfl⟩
  have hslash := congr_fun (SlashInvariantForm.slash_action_eqn E4MF
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) hγ) z
  change ((E4MF : ℍ → ℂ) ∣[(4 : ℤ)] γ) z = E4MF z at hslash
  rw [ModularForm.SL_slash_apply] at hslash
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (z : ℂ) = slDenom γ z := rfl
  have hden_ne : slDenom γ z ≠ 0 := slDenom_ne_zero_hecke γ z
  have hzpow : (slDenom γ z : ℂ) ^ (-4 : ℤ) = ((slDenom γ z) ^ 4)⁻¹ := by
    rw [zpow_neg]
    rfl
  rw [hden, hzpow] at hslash
  calc E4MF (γ • z) = (E4MF (γ • z) * (slDenom γ z ^ 4)⁻¹) * slDenom γ z ^ 4 := by
        field_simp [pow_ne_zero 4 hden_ne]
    _ = E4MF z * slDenom γ z ^ 4 := by rw [hslash]
    _ = slDenom γ z ^ 4 * E4MF z := by ring

private lemma sigma_le_pow {k n : ℕ} (hn : 0 < n) : σ k n ≤ n ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_apply]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
    have hd' := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd'.1 hn, Nat.le_of_dvd hn hd'.1⟩
  calc ∑ d ∈ n.divisors, d ^ k
      ≤ ∑ d ∈ Finset.Icc 1 n, d ^ k := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ _d ∈ Finset.Icc 1 n, n ^ k := Finset.sum_le_sum fun d hd =>
        Nat.pow_le_pow_left (Finset.mem_Icc.mp hd).2 k
    _ = n * n ^ k := by simp [Nat.card_Icc]
    _ = n ^ (k + 1) := by rw [pow_succ']

private lemma pow_four_le_two_pow (n : ℕ) : (n : ℝ) ^ 4 ≤ 256 * (2 : ℝ) ^ n := by
  -- direct elementary bound: n^4 <= 256 * 2^n by induction or splitting n <= 16
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 17
      · interval_cases n <;> norm_num
      · have hn17 : 17 ≤ n := by omega
        have hstep : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ 4 ≤ 2 := by
          have hn1 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ n - 1 by omega)
          have hdiv : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
            have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by linarith
            have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
            rw [hn_eq]; field_simp [hne]
          rw [hdiv]
          have hle : (1 : ℝ) + 1 / ((n - 1 : ℕ) : ℝ) ≤ 17 / 16 := by
            have : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hn1
            linarith
          calc (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ 4 ≤ (17 / 16 : ℝ) ^ 4 :=
                pow_le_pow_left₀ (by positivity) hle 4
            _ ≤ 2 := by norm_num
        have hprev := ih (n - 1) (by omega)
        have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n - 1 by omega)
        calc (n : ℝ) ^ 4 = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ 4 := by
              field_simp [hm_pos.ne']
          _ ≤ 2 * (256 * (2 : ℝ) ^ (n - 1)) :=
              mul_le_mul hstep hprev (by positivity) (by positivity)
          _ = 256 * (2 : ℝ) ^ n := by
              conv_rhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm]
              rw [pow_succ']
              ring

private lemma E4MF_hasSum (z : ℍ) :
    HasSum (fun n : ℕ => (E4_int n : ℂ) * (qOf (z : ℂ)) ^ n) (E4MF z) := by
  have hq := EisensteinSeries.q_expansion_bernoulli (k := 4) (by decide) (by decide) z
  change E4MF z = _ at hq
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  rw [hb4] at hq
  have hcoeff : (2 * ((4 : ℕ) : ℂ) / ((-1 / 30 : ℚ) : ℂ)) = -240 := by norm_num
  rw [hcoeff] at hq
  have hsumm : Summable (fun n : ℕ => (E4_int n : ℂ) * (qOf (z : ℂ)) ^ n) := by
    have hq_norm : ‖qOf (z : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using qOf_mem_ball z.im_pos
    let s : ℝ := (‖qOf (z : ℂ)‖ + 1) / 2
    have hs_pos : 0 < s := by positivity
    have hq_lt_s : ‖qOf (z : ℂ)‖ < s := by dsimp [s]; linarith
    have hs_lt1 : s < 1 := by dsimp [s]; linarith
    have hgeom : Summable (fun n : ℕ => (240 * 256 * (2 / (1 / s - 1)) ^ 4) * s ^ n) :=
      (summable_geometric_of_lt_one hs_pos.le hs_lt1).mul_left _
    -- simpler: use summable_norm_of_ball? No, bound (n:ℝ)^4 * ‖q‖^n <= C * s^n via ρ := ‖q‖/s
    let ρ : ℝ := ‖qOf (z : ℂ)‖ / s
    have hρ_nonneg : 0 ≤ ρ := by positivity
    have hρ_lt : ρ < 1 := (div_lt_one hs_pos).mpr hq_lt_s
    have hsum_q : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (n : ℝ) ^ 4 * r ^ n) := by
      intro r hr0 hr1
      rcases eq_or_ne r 0 with rfl | hr0'
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn => by
          have : n ≠ 0 := by simpa using hn
          simp [this]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
        let u : ℝ := (r + 1) / 2
        have hru : r < u := by dsimp [u]; linarith
        have hu1 : u < 1 := by dsimp [u]; linarith
        let δ : ℝ := (u / r) ^ (1 / 4 : ℝ) - 1
        have h1ur : 1 < u / r := (one_lt_div hr_pos).mpr hru
        have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow h1ur (by norm_num))
        have hpow_sum : Summable (fun n : ℕ => ((1 / δ) ^ 4) * u ^ n) :=
          (summable_geometric_of_lt_one (by positivity) hu1).mul_left _
        refine Summable.of_norm_bounded hpow_sum fun n => ?_
        have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
        have h1δ4 : (1 + δ) ^ 4 = u / r := by
          dsimp [δ]
          rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hbern4 : ((n : ℝ) * δ) ^ 4 ≤ ((1 + δ) ^ n) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        rw [← pow_mul, mul_comm n 4, pow_mul, h1δ4] at hbern4
        have hmul := mul_le_mul_of_nonneg_right hbern4 (pow_nonneg hr0 n)
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr0')] at hmul
        rw [Real.norm_of_nonneg (by positivity)]
        calc (n : ℝ) ^ 4 * r ^ n = (1 / δ) ^ 4 * ((n : ℝ) * δ) ^ 4 * r ^ n := by
              field_simp [hδ_pos.ne']
          _ = (1 / δ) ^ 4 * (((n : ℝ) * δ) ^ 4 * r ^ n) := by ring
          _ ≤ (1 / δ) ^ 4 * u ^ n := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hMain := (hsum_q ‖qOf (z : ℂ)‖ (norm_nonneg _) hq_norm).mul_left (240 : ℝ) |>.add
      (summable_geometric_of_lt_one (norm_nonneg _) hq_norm)
    refine Summable.of_norm_bounded hMain fun n => ?_
    rw [norm_mul, norm_pow]
    rcases n with _ | n
    · simp [E4_int]
    · have hsig : (E4_int (n + 1) : ℂ) = 240 * (σ 3 (n + 1) : ℂ) := by
        simp [E4_int, sigmaNat_eq_sigma (Nat.succ_pos n)]
      rw [hsig, norm_mul, Complex.norm_natCast]
      have hle : (σ 3 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast sigma_le_pow (Nat.succ_pos n)
      have hBpos : 0 ≤ ‖qOf (z : ℂ)‖ ^ (n + 1) := pow_nonneg (norm_nonneg _) _
      calc ‖(240 : ℂ)‖ * (σ 3 (n + 1) : ℝ) * ‖qOf (z : ℂ)‖ ^ (n + 1)
          ≤ 240 * ((n + 1 : ℕ) : ℝ) ^ 4 * ‖qOf (z : ℂ)‖ ^ (n + 1) := by
            rw [show ‖(240 : ℂ)‖ = 240 from Complex.norm_natCast 240]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hBpos
        _ ≤ 240 * (((n + 1 : ℕ) : ℝ) ^ 4 * ‖qOf (z : ℂ)‖ ^ (n + 1)) + ‖qOf (z : ℂ)‖ ^ (n + 1) := by
            rw [mul_assoc]
            exact le_add_of_nonneg_right hBpos
  have hpnat_sum : Summable (fun n : ℕ+ => (E4_int (n : ℕ) : ℂ) * (qOf (z : ℂ)) ^ (n : ℕ)) :=
    (Equiv.pnatEquivNat.symm.summable_iff).mp
      (by simpa [Equiv.pnatEquivNat] using (summable_nat_add_iff 1).mpr hsumm)
  have hpnat : HasSum (fun n : ℕ+ => (E4_int (n : ℕ) : ℂ) * (qOf (z : ℂ)) ^ (n : ℕ))
      (240 * ∑' n : ℕ+, (σ 3 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ ((n : ℕ) : ℤ)) := by
    have hcongr : (fun n : ℕ+ => (E4_int (n : ℕ) : ℂ) * (qOf (z : ℂ)) ^ (n : ℕ)) =
        fun n : ℕ+ => 240 * ((σ 3 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ ((n : ℕ) : ℤ)) := by
      funext n
      have hnpos : 0 < (n : ℕ) := n.pos
      simp [E4_int, hnpos.ne', sigmaNat_eq_sigma hnpos, qOf, zpow_natCast, mul_assoc]
    rw [hcongr, ← tsum_mul_left]
    have hs_inner : Summable (fun n : ℕ+ => (σ 3 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ ((n : ℕ) : ℤ)) := by
      have hinv : (240 : ℂ) ≠ 0 := by norm_num
      have hpnat' := hpnat_sum.mul_left (240 : ℂ)⁻¹
      refine hpnat'.congr fun n => ?_
      rw [congrFun hcongr n]
      ring
    exact (hs_inner.mul_left 240).hasSum
  have hfin := hasSum_pnat_const_add (c₀ := 1) (by simp [E4_int]) (qOf_mem_ball z.im_pos) hsumm hpnat
  rw [show (4 - 1 : ℕ) = 3 from rfl] at hq
  have hval : E4MF z = (1 : ℂ) + 240 * ∑' n : ℕ+, (σ 3 (n : ℕ) : ℂ) *
      cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ ((n : ℕ) : ℤ) := by
    rw [hq]
    ring
  rw [hval]
  exact hfin

def E4Form : M11Form 2 where
  toFun z := E4MF z
  gamma0 γ z := by simpa using E4MF_gamma (γ : SL(2, ℤ)) z
  coeff n := (E4_int n : ℂ)
  coeff_bound := by
    refine ⟨240 * 256, 2, by norm_num, by norm_num, fun n => ?_⟩
    rcases n with _ | n
    · simp [E4_int]; norm_num
    · have hsig : (E4_int (n + 1) : ℂ) = 240 * (σ 3 (n + 1) : ℂ) := by
        simp [E4_int, sigmaNat_eq_sigma (Nat.succ_pos n)]
      rw [hsig, norm_mul, Complex.norm_natCast]
      have hle : (σ 3 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast sigma_le_pow (Nat.succ_pos n)
      calc ‖(240 : ℂ)‖ * (σ 3 (n + 1) : ℝ)
          ≤ 240 * ((n + 1 : ℕ) : ℝ) ^ 4 := by
            rw [show ‖(240 : ℂ)‖ = 240 from Complex.norm_natCast 240]
            exact mul_le_mul_of_nonneg_left hle (by norm_num)
        _ ≤ 240 * (256 * (2 : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_four_le_two_pow (n + 1)) (by norm_num)
        _ = 240 * 256 * (2 : ℝ) ^ (n + 1) := by ring
  hasSum z := E4MF_hasSum z
  w11_coeff n := 121 * (E4_11_int n : ℂ)
  w11_bound := by
    refine ⟨121 * (240 * 256), 2, by norm_num, by norm_num, fun n => ?_⟩
    rw [norm_mul, show ‖(121 : ℂ)‖ = 121 by norm_num]
    rcases n with _ | n
    · have hv : (E4_11_int 0 : ℤ) = 1 := by simp [E4_11_int]
      rw [hv, Int.cast_one, norm_one]
      norm_num
    · by_cases hdvd : 11 ∣ n + 1
      · have hq_pos : 0 < (n + 1) / 11 :=
          Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by norm_num)
        have hsig : (E4_11_int (n + 1) : ℂ) = 240 * (σ 3 ((n + 1) / 11) : ℂ) := by
          simp [E4_11_int, hdvd, sigmaNat_eq_sigma hq_pos]
        rw [hsig, norm_mul, Complex.norm_natCast]
        have hle : (σ 3 ((n + 1) / 11) : ℝ) ≤ (((n + 1) / 11 : ℕ) : ℝ) ^ 4 := by
          exact_mod_cast sigma_le_pow hq_pos
        have hle2 : (((n + 1) / 11 : ℕ) : ℝ) ^ 4 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self (n + 1) 11) 4
        have h1 : ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 256 * (2 : ℝ) ^ (n + 1) := pow_four_le_two_pow (n + 1)
        calc 121 * (‖(240 : ℂ)‖ * (σ 3 ((n + 1) / 11) : ℝ))
            ≤ 121 * (240 * ((n + 1 : ℕ) : ℝ) ^ 4) := by
              rw [show ‖(240 : ℂ)‖ = 240 from Complex.norm_natCast 240]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hle.trans hle2) (by norm_num)) (by norm_num)
          _ ≤ 121 * (240 * (256 * (2 : ℝ) ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num)
          _ = 121 * (240 * 256) * (2 : ℝ) ^ (n + 1) := by ring
      · have h0 : (E4_11_int (n + 1) : ℤ) = 0 := by simp [E4_11_int, hdvd]
        rw [h0, Int.cast_zero, norm_zero, mul_zero]
        positivity
  w11_hasSum z := by
    have hE4S : E4MF (w11 z) = (11 : ℂ) ^ 4 * (z : ℂ) ^ 4 * E4MF (mul11 z) := by
      rw [w11, E4MF_gamma ModularGroup.S (mul11 z), slDenom_eval_hecke]
      have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
      have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
      rw [hS10, hS11, mul11_coe]
      push_cast
      ring
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have hEq : (11 : ℂ)⁻¹ ^ 2 * (z : ℂ)⁻¹ ^ (2 * 2) * E4MF (w11 z) = 121 * E4MF (mul11 z) := by
      rw [show (2 * 2 : ℕ) = 4 from by ring, hE4S, inv_pow, inv_pow]
      field_simp [h11, hz, pow_ne_zero 2 h11, pow_ne_zero 4 hz]
      ring
    rw [hEq]
    have hm := (E4MF_hasSum (mul11 z)).mul_left (121 : ℂ)
    have hq11 : qOf (mul11 z : ℂ) = qOf (z : ℂ) ^ 11 := by
      dsimp [qOf, mul11]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hq11] at hm
    classical
    have hcomp : HasSum (fun m : ℕ =>
        if m ∈ Set.range (11 * · : ℕ → ℕ) then
          121 * ((E4_int (m / 11) : ℂ) * (qOf (z : ℂ)) ^ (11 * (m / 11)))
        else 0) (121 * E4MF (mul11 z)) := by
      have hinj : Function.Injective (11 * · : ℕ → ℕ) := mul_right_injective₀ (by norm_num)
      refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
      · intro m hm_not
        rw [if_neg hm_not]
      · have hre : (fun m : ℕ =>
            if m ∈ Set.range (11 * · : ℕ → ℕ) then
              121 * ((E4_int (m / 11) : ℂ) * (qOf (z : ℂ)) ^ (11 * (m / 11)))
            else 0) ∘ (fun x => 11 * x)
          = fun m => 121 * ((E4_int m : ℂ) * (qOf (z : ℂ) ^ 11) ^ m) := by
          funext m
          simp only [Function.comp_apply]
          have hmem : 11 * m ∈ Set.range (11 * · : ℕ → ℕ) := ⟨m, rfl⟩
          rw [if_pos hmem, Nat.mul_div_cancel_left m (by norm_num)]
          ring
        rw [hre]
        exact hm
    refine hcomp.congr_fun fun m => ?_
    by_cases hdvd : 11 ∣ m
    · have hmem : m ∈ Set.range (11 * · : ℕ → ℕ) := by
        obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, rfl⟩
      rw [if_pos hmem]
      rcases m with _ | m
      · simp [E4_11_int, E4_int]
      · have hq_pos : 0 < (m + 1) / 11 :=
            Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) (by norm_num)
        have hm11 : 11 * ((m + 1) / 11) = m + 1 := Nat.mul_div_cancel' hdvd
        have hE11 : (E4_11_int (m + 1) : ℂ) = 240 * (σ 3 ((m + 1) / 11) : ℂ) := by
          simp [E4_11_int, hdvd, sigmaNat_eq_sigma hq_pos]
        have hE4 : (E4_int ((m + 1) / 11) : ℂ) = 240 * (σ 3 ((m + 1) / 11) : ℂ) := by
          simp [E4_int, hq_pos.ne', sigmaNat_eq_sigma hq_pos]
        rw [hE11, hE4, hm11]
        ring
    · have hmem : m ∉ Set.range (11 * · : ℕ → ℕ) := fun ⟨k, hk⟩ => hdvd ⟨k, hk.symm⟩
      rw [if_neg hmem]
      rcases m with _ | m
      · exfalso; exact hdvd ⟨0, rfl⟩
      · simp [E4_11_int, hdvd]

def E4_11Form : M11Form 2 where
  toFun z := E4MF (mul11 z)
  gamma0 γ z := by
    rw [mul11_gamma0_smul, E4MF_gamma (mul11ConjSL γ) (mul11 z), slDenom_mul11ConjSL]
  coeff n := (E4_11_int n : ℂ)
  coeff_bound := by
    obtain ⟨A, r, hA, hr, h⟩ := E4Form.w11_bound
    refine ⟨A, r, hA, hr, fun n => ?_⟩
    have hn := h n
    change ‖121 * (E4_11_int n : ℂ)‖ ≤ A * r ^ n at hn
    rw [norm_mul, show ‖(121 : ℂ)‖ = 121 by norm_num] at hn
    nlinarith [norm_nonneg (E4_11_int n : ℂ)]
  hasSum z := by
    have h := (E4Form.w11_hasSum z).mul_left (121 : ℂ)⁻¹
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have hE4S : E4MF (w11 z) = (11 : ℂ) ^ 4 * (z : ℂ) ^ 4 * E4MF (mul11 z) := by
      rw [w11, E4MF_gamma ModularGroup.S (mul11 z), slDenom_eval_hecke]
      have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
      have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
      rw [hS10, hS11, mul11_coe]; push_cast; ring
    have hEq : (121 : ℂ)⁻¹ * ((11 : ℂ)⁻¹ ^ 2 * (z : ℂ)⁻¹ ^ (2 * 2) * E4Form.toFun (w11 z)) = E4MF (mul11 z) := by
      have hto : E4Form.toFun (w11 z) = E4MF (w11 z) := rfl
      rw [hto, show (2 * 2 : ℕ) = 4 from by ring, hE4S, inv_pow, inv_pow]
      field_simp [h11, hz, pow_ne_zero 2 h11, pow_ne_zero 4 hz]
      ring
    rw [hEq] at h
    refine h.congr_fun fun n => ?_
    change (E4_11_int n : ℂ) * qOf (z : ℂ) ^ n =
      (121 : ℂ)⁻¹ * (121 * (E4_11_int n : ℂ) * qOf (z : ℂ) ^ n)
    ring
  w11_coeff n := (1 / 121 : ℂ) * (E4_int n : ℂ)
  w11_bound := by
    obtain ⟨A, r, hA, hr, h⟩ := E4Form.coeff_bound
    refine ⟨A, r, hA, hr, fun n => ?_⟩
    rw [norm_mul, show ‖(1 / 121 : ℂ)‖ = 1 / 121 by norm_num]
    calc (1 / 121 : ℝ) * ‖(E4_int n : ℂ)‖ ≤ 1 * (A * r ^ n) :=
          mul_le_mul (by norm_num) (h n) (norm_nonneg _) (by positivity)
      _ = A * r ^ n := one_mul _
  w11_hasSum z := by
    rw [mul11_w11, E4MF_gamma ModularGroup.S z, slDenom_eval_hecke]
    have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
    have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
    rw [hS10, hS11]
    simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hEq : (11 : ℂ)⁻¹ ^ 2 * (z : ℂ)⁻¹ ^ (2 * 2) * ((z : ℂ) ^ 4 * E4MF z) = (1 / 121 : ℂ) * E4MF z := by
      rw [show (2 * 2 : ℕ) = 4 from by ring, inv_pow, inv_pow]
      field_simp [h11, hz, pow_ne_zero 2 h11, pow_ne_zero 4 hz]
      ring
    rw [hEq]
    refine ((E4MF_hasSum z).mul_left (1 / 121 : ℂ)).congr_fun fun n => ?_
    ring

private lemma E2_hasSum (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else -24 * (σ 1 n : ℂ)) * (qOf (z : ℂ)) ^ n)
      (EisensteinSeries.E2 z) := by
  have hG2 := EisensteinSeries.G2_eq_tsum_cexp z
  have hE2_def : EisensteinSeries.E2 z = (1 / (2 * riemannZeta 2)) * EisensteinSeries.G2 z := rfl
  rw [hG2, riemannZeta_two] at hE2_def
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hE2_eq : EisensteinSeries.E2 z =
      1 - 24 * ∑' n : ℕ+, (σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
    rw [hE2_def]
    field_simp [hpi]
    ring
  have hsumm : Summable (fun n : ℕ => (if n = 0 then (1 : ℂ) else -24 * (σ 1 n : ℂ)) * (qOf (z : ℂ)) ^ n) := by
    have hq_norm : ‖qOf (z : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using qOf_mem_ball z.im_pos
    have hsum_sq : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖qOf (z : ℂ)‖ ^ n) := by
      rcases eq_or_ne ‖qOf (z : ℂ)‖ 0 with h0 | hpos
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn => by
          have : n ≠ 0 := by simpa using hn
          simp [h0, this]
      · have hr_pos : 0 < ‖qOf (z : ℂ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpos)
        let u : ℝ := (‖qOf (z : ℂ)‖ + 1) / 2
        have hru : ‖qOf (z : ℂ)‖ < u := by dsimp [u]; linarith
        have hu1 : u < 1 := by dsimp [u]; linarith
        let δ : ℝ := (u / ‖qOf (z : ℂ)‖) ^ (1 / 2 : ℝ) - 1
        have h1ur : 1 < u / ‖qOf (z : ℂ)‖ := (one_lt_div hr_pos).mpr hru
        have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_rpow h1ur (by norm_num))
        have hpow_sum : Summable (fun n : ℕ => ((1 / δ) ^ 2) * u ^ n) :=
          (summable_geometric_of_lt_one (by positivity) hu1).mul_left _
        refine Summable.of_norm_bounded hpow_sum fun n => ?_
        have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
        have h1δ2 : (1 + δ) ^ 2 = u / ‖qOf (z : ℂ)‖ := by
          dsimp [δ]
          rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hbern2 : ((n : ℝ) * δ) ^ 2 ≤ ((1 + δ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [← pow_mul, mul_comm n 2, pow_mul, h1δ2] at hbern2
        have hq_nn : (0 : ℝ) ≤ ‖qOf (z : ℂ)‖ := norm_nonneg (qOf (z : ℂ))
        have hmul := mul_le_mul_of_nonneg_right hbern2 (pow_nonneg hq_nn n)
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')] at hmul
        rw [Real.norm_of_nonneg (by positivity)]
        calc (n : ℝ) ^ 2 * ‖qOf (z : ℂ)‖ ^ n = (1 / δ) ^ 2 * (((n : ℝ) * δ) ^ 2 * ‖qOf (z : ℂ)‖ ^ n) := by
              field_simp [hδ_pos.ne']
          _ ≤ (1 / δ) ^ 2 * u ^ n := mul_le_mul_of_nonneg_left hmul (by positivity)
    have hMain := (hsum_sq.mul_left 24).add (summable_geometric_of_lt_one (norm_nonneg _) hq_norm)
    refine Summable.of_norm_bounded hMain fun n => ?_
    rw [norm_mul, norm_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_mul, norm_neg,
        show ‖(24 : ℂ)‖ = 24 by norm_num, Complex.norm_natCast]
      have hle : (σ 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast sigma_le_pow (Nat.succ_pos n)
      calc 24 * (σ 1 (n + 1) : ℝ) * ‖qOf (z : ℂ)‖ ^ (n + 1)
          ≤ 24 * ((n + 1 : ℕ) : ℝ) ^ 2 * ‖qOf (z : ℂ)‖ ^ (n + 1) := by
            gcongr
        _ ≤ 24 * (↑(n + 1) ^ 2 * ‖qOf (z : ℂ)‖ ^ (n + 1)) + ‖qOf (z : ℂ)‖ ^ (n + 1) := by
            linarith [pow_nonneg (norm_nonneg (qOf (z : ℂ))) (n + 1)]
  have hpnat_sum : Summable (fun n : ℕ+ => (-24 * (σ 1 (n : ℕ) : ℂ)) * (qOf (z : ℂ)) ^ (n : ℕ)) :=
    (Equiv.pnatEquivNat.symm.summable_iff).mp (by
      simpa [Equiv.pnatEquivNat] using (summable_nat_add_iff 1).mpr hsumm)
  have hs_inner : Summable (fun n : ℕ+ => (σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
    have hp' := hpnat_sum.mul_left (-24 : ℂ)⁻¹
    refine hp'.congr fun n => ?_
    dsimp [qOf]
    field_simp [show (-24 : ℂ) ≠ 0 by norm_num]
  have hpnat : HasSum (fun n : ℕ+ =>
      (if (n : ℕ) = 0 then (1 : ℂ) else -24 * (σ 1 (n : ℕ) : ℂ)) * (qOf (z : ℂ)) ^ (n : ℕ))
      (-24 * ∑' n : ℕ+, (σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
    have hcongr : (fun n : ℕ+ =>
        (if (n : ℕ) = 0 then (1 : ℂ) else -24 * (σ 1 (n : ℕ) : ℂ)) * (qOf (z : ℂ)) ^ (n : ℕ)) =
        fun n : ℕ+ => (-24 : ℂ) * ((σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
      funext n
      dsimp [qOf]
      simp
      ring
    rw [hcongr]
    exact (hs_inner.hasSum).mul_left (-24 : ℂ)
  have hfin := hasSum_pnat_const_add (c₀ := 1) (by simp) (qOf_mem_ball z.im_pos) hsumm hpnat
  rw [hE2_eq]
  have hv : ((1 : ℂ) + -24 * ∑' n : ℕ+, (σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) =
      1 - 24 * ∑' n : ℕ+, (σ 1 (n : ℕ) : ℂ) * cexp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ) := by
    ring
  rw [← hv]
  exact hfin

private lemma E2_gamma (γ : SL(2, ℤ)) (z : ℍ) :
    EisensteinSeries.E2 (γ • z) =
      slDenom γ z ^ 2 * EisensteinSeries.E2 z -
        (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ)) * slDenom γ z := by
  have hslash := congr_fun (EisensteinSeries.E2_slash_action γ) z
  change (EisensteinSeries.E2 ∣[(2 : ℤ)] γ) z =
    EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) * EisensteinSeries.D2 γ z at hslash
  rw [ModularForm.SL_slash_def] at hslash
  dsimp only at hslash
  have hden : UpperHalfPlane.denom γ z = slDenom γ z := rfl
  have hden_ne : slDenom γ z ≠ 0 := slDenom_ne_zero_hecke γ z
  have hzpow : (slDenom γ z : ℂ) ^ (-2 : ℤ) = ((slDenom γ z) ^ 2)⁻¹ := by
    rw [zpow_neg]
    rfl
  rw [hden, hzpow] at hslash
  dsimp [EisensteinSeries.D2] at hslash
  rw [hden] at hslash
  have hslash' : EisensteinSeries.E2 ((γ : SL(2, ℤ)) • z) * (slDenom γ z ^ 2)⁻¹ =
      EisensteinSeries.E2 z -
        (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) / slDenom γ z) :=
    hslash
  calc EisensteinSeries.E2 (γ • z)
      = (EisensteinSeries.E2 (γ • z) * (slDenom γ z ^ 2)⁻¹) * slDenom γ z ^ 2 := by
          field_simp [pow_ne_zero 2 hden_ne]
    _ = (EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) *
          (2 * Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ) / slDenom γ z)) * slDenom γ z ^ 2 := by
          rw [hslash']
    _ = slDenom γ z ^ 2 * EisensteinSeries.E2 z -
          (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I * ((γ 1 0 : ℤ) : ℂ)) * slDenom γ z := by
          field_simp [hden_ne]

def E2_11Fun (z : ℍ) : ℂ :=
  (11 * EisensteinSeries.E2 (mul11 z) - EisensteinSeries.E2 z) / 2

def E2_11Form : M11Form 1 where
  toFun := E2_11Fun
  gamma0 γ z := by
    show (11 * EisensteinSeries.E2 (mul11 ((γ : SL(2, ℤ)) • z)) -
        EisensteinSeries.E2 ((γ : SL(2, ℤ)) • z)) / 2 =
      slDenom (γ : SL(2, ℤ)) z ^ (2 * 1) *
        ((11 * EisensteinSeries.E2 (mul11 z) - EisensteinSeries.E2 z) / 2)
    rw [mul11_gamma0_smul, E2_gamma (mul11ConjSL γ) (mul11 z), E2_gamma (γ : SL(2, ℤ)) z,
      slDenom_mul11ConjSL]
    have hc' : (11 : ℂ) * ((mul11ConjSL γ 1 0 : ℤ) : ℂ) = (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) := by
      exact_mod_cast mul11ConjSL_10 γ
    calc (11 * (slDenom (γ : SL(2, ℤ)) z ^ 2 * EisensteinSeries.E2 (mul11 z) -
            1 / (2 * riemannZeta 2) * (2 * Real.pi * Complex.I * ((mul11ConjSL γ 1 0 : ℤ) : ℂ)) *
              slDenom (γ : SL(2, ℤ)) z) -
          (slDenom (γ : SL(2, ℤ)) z ^ 2 * EisensteinSeries.E2 z -
            1 / (2 * riemannZeta 2) * (2 * Real.pi * Complex.I * (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ)) *
              slDenom (γ : SL(2, ℤ)) z)) / 2
        = slDenom (γ : SL(2, ℤ)) z ^ 2 * ((11 * EisensteinSeries.E2 (mul11 z) - EisensteinSeries.E2 z) / 2) +
            1 / (2 * riemannZeta 2) * (2 * Real.pi * Complex.I * slDenom (γ : SL(2, ℤ)) z / 2) *
              (((γ : SL(2, ℤ)) 1 0 : ℤ) - 11 * ((mul11ConjSL γ 1 0 : ℤ) : ℂ)) := by ring
      _ = slDenom (γ : SL(2, ℤ)) z ^ (2 * 1) * ((11 * EisensteinSeries.E2 (mul11 z) - EisensteinSeries.E2 z) / 2) := by
          rw [hc']; ring
  coeff n := (E2_11_int n : ℂ)
  coeff_bound := by
    refine ⟨12 * 12 * 256, 2, by norm_num, by norm_num, fun n => ?_⟩
    rcases n with _ | n
    · simp [E2_11_int]; norm_num
    · have h1 : (σ 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
        have hs1 : (σ 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast sigma_le_pow (Nat.succ_pos n)
        have h24 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
        exact hs1.trans h24
      have h2 : (if 11 ∣ n + 1 then (11 : ℝ) * (σ 1 ((n + 1) / 11) : ℝ) else 0) ≤
          11 * ((n + 1 : ℕ) : ℝ) ^ 4 := by
        split_ifs with hdvd
        · have hq : 0 < (n + 1) / 11 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by norm_num)
          have hs := (show (σ 1 ((n + 1) / 11) : ℝ) ≤ (((n + 1) / 11 : ℕ) : ℝ) ^ 2 from by
            exact_mod_cast sigma_le_pow hq)
          have hle1 : (((n + 1) / 11 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self (n + 1) 11) 2
          have hle2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
          gcongr; exact hs.trans (hle1.trans hle2)
        · positivity
      have hsub : ‖(E2_11_int (n + 1) : ℂ)‖ ≤ 12 * (12 * ((n + 1 : ℕ) : ℝ) ^ 4) := by
        dsimp [E2_11_int]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          sigmaNat_eq_sigma (Nat.succ_pos n)]
        split_ifs with hdvd
        · have hq : 0 < (n + 1) / 11 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by norm_num)
          rw [sigmaNat_eq_sigma hq]
          push_cast
          rw [norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]
          have htri := norm_sub_le ((σ 1 (n + 1) : ℂ)) (11 * (σ 1 ((n + 1) / 11) : ℂ))
          rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, show ‖(11 : ℂ)‖ = 11 by norm_num] at htri
          push_cast at h1
          rw [if_pos hdvd] at h2
          push_cast at h2
          linarith
        · push_cast
          rw [sub_zero, norm_mul, Complex.norm_natCast, show ‖(12 : ℂ)‖ = 12 by norm_num]
          push_cast at h1
          linarith
      calc ‖(E2_11_int (n + 1) : ℂ)‖ ≤ 12 * (12 * ((n + 1 : ℕ) : ℝ) ^ 4) := hsub
        _ ≤ 12 * (12 * (256 * (2 : ℝ) ^ (n + 1))) := by gcongr; exact pow_four_le_two_pow (n + 1)
        _ = 12 * 12 * 256 * (2 : ℝ) ^ (n + 1) := by ring
  hasSum z := by
    have h1 := E2_hasSum z
    have h11_raw := (E2_hasSum (mul11 z)).mul_left (11 : ℂ)
    have hq11 : qOf (mul11 z : ℂ) = qOf (z : ℂ) ^ 11 := by
      dsimp [qOf, mul11]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq11] at h11_raw
    have h11 : HasSum (fun m : ℕ =>
        (if 11 ∣ m then 11 * (if m / 11 = 0 then (1 : ℂ) else -24 * (σ 1 (m / 11) : ℂ)) else 0) *
          (qOf (z : ℂ)) ^ m) (11 * EisensteinSeries.E2 (mul11 z)) := by
      have hinj : Function.Injective (11 * · : ℕ → ℕ) := mul_right_injective₀ (by norm_num)
      refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
      · intro m hm_not
        have hnd : ¬11 ∣ m := fun ⟨k, hk⟩ => hm_not ⟨k, hk.symm⟩
        simp [hnd]
      · have hre : (fun m : ℕ =>
            (if 11 ∣ m then 11 * (if m / 11 = 0 then (1 : ℂ) else -24 * (σ 1 (m / 11) : ℂ)) else 0) *
              (qOf (z : ℂ)) ^ m) ∘ (fun x => 11 * x)
          = fun m =>
            11 * ((if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ)) * (qOf (z : ℂ) ^ 11) ^ m) := by
          funext m
          simp only [Function.comp_apply]
          rw [if_pos (show 11 ∣ 11 * m from ⟨m, rfl⟩),
            Nat.mul_div_cancel_left m (by norm_num : (0 : ℕ) < 11)]
          ring
        rw [hre]
        exact h11_raw
    have hcomb := (h11.sub h1).mul_left (1 / 2 : ℂ)
    rw [show E2_11Fun z =
      (1 / 2 : ℂ) * (11 * EisensteinSeries.E2 (mul11 z) - EisensteinSeries.E2 z) from by
      dsimp [E2_11Fun]; ring]
    refine hcomb.congr_fun fun m => ?_
    rcases m with _ | m
    · simp [E2_11_int]; ring
    · by_cases hdvd : 11 ∣ m + 1
      · have hq : 0 < (m + 1) / 11 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) (by norm_num)
        simp only [E2_11_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hdvd, hq.ne', sigmaNat_eq_sigma (Nat.succ_pos m), sigmaNat_eq_sigma hq]
        push_cast; ring
      · simp only [E2_11_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hdvd, sigmaNat_eq_sigma (Nat.succ_pos m)]
        push_cast; ring
  w11_coeff n := -(E2_11_int n : ℂ)
  w11_bound := by
    refine ⟨12 * 12 * 256, 2, by norm_num, by norm_num, fun n => ?_⟩
    rw [norm_neg]
    -- reuse bound from coeff_bound
    rcases n with _ | n
    · simp [E2_11_int]; norm_num
    · have h1 : (σ 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
        have hs1 : (σ 1 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast sigma_le_pow (Nat.succ_pos n)
        have h24 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
        exact hs1.trans h24
      have hsub : ‖(E2_11_int (n + 1) : ℂ)‖ ≤ 12 * (12 * ((n + 1 : ℕ) : ℝ) ^ 4) := by
        dsimp [E2_11_int]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          sigmaNat_eq_sigma (Nat.succ_pos n)]
        split_ifs with hdvd
        · have hq : 0 < (n + 1) / 11 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) (by norm_num)
          rw [sigmaNat_eq_sigma hq]
          push_cast
          rw [norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]
          have htri := norm_sub_le ((σ 1 (n + 1) : ℂ)) (11 * (σ 1 ((n + 1) / 11) : ℂ))
          rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, show ‖(11 : ℂ)‖ = 11 by norm_num] at htri
          push_cast at h1
          have hq_le : (((n + 1) / 11 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self (n + 1) 11) 2
          have hqs : (σ 1 ((n + 1) / 11) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
            have hs' : (σ 1 ((n + 1) / 11) : ℝ) ≤ (((n + 1) / 11 : ℕ) : ℝ) ^ 2 := by exact_mod_cast sigma_le_pow hq
            have h24 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n) (by norm_num)
            exact hs'.trans (hq_le.trans h24)
          push_cast at hqs
          linarith
        · push_cast
          rw [sub_zero, norm_mul, Complex.norm_natCast, show ‖(12 : ℂ)‖ = 12 by norm_num]
          push_cast at h1
          linarith
      calc ‖(E2_11_int (n + 1) : ℂ)‖ ≤ 12 * (12 * ((n + 1 : ℕ) : ℝ) ^ 4) := hsub
        _ ≤ 12 * (12 * (256 * (2 : ℝ) ^ (n + 1))) := by gcongr; exact pow_four_le_two_pow (n + 1)
        _ = 12 * 12 * 256 * (2 : ℝ) ^ (n + 1) := by ring
  w11_hasSum z := by
    have hE2_S : EisensteinSeries.E2 (ModularGroup.S • z) =
        (z : ℂ) ^ 2 * EisensteinSeries.E2 z -
          (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I) * (z : ℂ) := by
      have h := E2_gamma ModularGroup.S z
      rw [slDenom_eval_hecke] at h
      have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
      have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
      rw [hS10, hS11] at h
      simpa using h
    have hE2_S11 : EisensteinSeries.E2 (w11 z) =
        (11 * (z : ℂ)) ^ 2 * EisensteinSeries.E2 (mul11 z) -
          (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I) * (11 * (z : ℂ)) := by
      have h := E2_gamma ModularGroup.S (mul11 z)
      rw [slDenom_eval_hecke] at h
      have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
      have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
      rw [hS10, hS11, mul11_coe] at h
      simpa [w11] using h
    have h11 : (11 : ℂ) ≠ 0 := by norm_num
    have hz : (z : ℂ) ≠ 0 := coe_ne_zero_H z
    have hEq : (11 : ℂ)⁻¹ ^ 1 * (z : ℂ)⁻¹ ^ (2 * 1) * E2_11Fun (w11 z) = -E2_11Fun z := by
      dsimp [E2_11Fun]
      rw [mul11_w11, hE2_S, hE2_S11]
      field_simp [h11, hz]
      ring
    rw [hEq]
    -- now negate hasSum z
    have hneg := (E2_hasSum z).neg
    have h11_raw := ((E2_hasSum (mul11 z)).mul_left (11 : ℂ)).neg
    have hq11 : qOf (mul11 z : ℂ) = qOf (z : ℂ) ^ 11 := by
      dsimp [qOf, mul11]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq11] at h11_raw
    have h11_h : HasSum (fun m : ℕ =>
        -(if 11 ∣ m then 11 * (if m / 11 = 0 then (1 : ℂ) else -24 * (σ 1 (m / 11) : ℂ)) else 0) *
          (qOf (z : ℂ)) ^ m) (-(11 * EisensteinSeries.E2 (mul11 z))) := by
      have hinj : Function.Injective (11 * · : ℕ → ℕ) := mul_right_injective₀ (by norm_num)
      refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
      · intro m hm_not
        have hnd : ¬11 ∣ m := fun ⟨k, hk⟩ => hm_not ⟨k, hk.symm⟩
        simp [hnd]
      · have hre : (fun m : ℕ =>
            -(if 11 ∣ m then 11 * (if m / 11 = 0 then (1 : ℂ) else -24 * (σ 1 (m / 11) : ℂ)) else 0) *
              (qOf (z : ℂ)) ^ m) ∘ (fun x => 11 * x)
          = fun m =>
            -(11 * ((if m = 0 then (1 : ℂ) else -24 * (σ 1 m : ℂ)) * (qOf (z : ℂ) ^ 11) ^ m)) := by
          funext m
          simp only [Function.comp_apply]
          rw [if_pos (show 11 ∣ 11 * m from ⟨m, rfl⟩),
            Nat.mul_div_cancel_left m (by norm_num : (0 : ℕ) < 11)]
          ring
        rw [hre]
        exact h11_raw
    have hcomb := (h11_h.sub hneg).mul_left (1 / 2 : ℂ)
    rw [show (-E2_11Fun z : ℂ) =
      (1 / 2 : ℂ) * (-(11 * EisensteinSeries.E2 (mul11 z)) - -EisensteinSeries.E2 z) from by
      dsimp [E2_11Fun]; ring]
    refine hcomb.congr_fun fun m => ?_
    rcases m with _ | m
    · simp [E2_11_int]; ring
    · by_cases hdvd : 11 ∣ m + 1
      · have hq : 0 < (m + 1) / 11 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hdvd) (by norm_num)
        simp only [E2_11_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hdvd, hq.ne', sigmaNat_eq_sigma (Nat.succ_pos m), sigmaNat_eq_sigma hq]
        push_cast; ring
      · simp only [E2_11_int, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hdvd, sigmaNat_eq_sigma (Nat.succ_pos m)]
        push_cast; ring

/-! ## Section 5: `X₄`, `Y₆`, Weight-12 & Weight-8 Identities, and `PowerSeries ℚ` Parametrization -/

def B2Form : M11Form 2 :=
  (1 / 240 : ℂ) • (E4Form - E4_11Form)

def AForm : M11Form 1 :=
  E2_11Form + (8 : ℂ) • f11Form

def X4Form : M11Form 2 :=
  (1 / 50 : ℂ) •
    ((-3025 : ℂ) • E4Form + (719950 : ℂ) • B2Form + (123 : ℂ) • (AForm * AForm) -
      (3730 : ℂ) • (AForm * f11Form) + (17850 : ℂ) • (f11Form * f11Form))

def VForm : M11Form 1 :=
  (1 / 5 : ℂ) • ((17 : ℂ) • f11Form - E2_11Form)

def Y6Form : M11Form 3 :=
  (60 : ℂ) • M11Form.mul (f11Form * f11Form) f11Form +
    M11Form.mul VForm (X4Form - (16 : ℂ) • (f11Form * f11Form))

private lemma B2Form_coeff (n : ℕ) : B2Form.coeff n = (B2_int n : ℂ) := by
  change (1 / 240 : ℂ) * ((E4_int n : ℂ) + (-1 : ℂ) * (E4_11_int n : ℂ)) = (B2_int n : ℂ)
  rcases n with _ | n
  · simp [E4_int, E4_11_int, B2_int]
  · by_cases hdvd : 11 ∣ n + 1
    · simp only [E4_int, E4_11_int, B2_int, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hdvd]
      push_cast; ring
    · simp only [E4_int, E4_11_int, B2_int, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, hdvd]
      push_cast; ring

private lemma AForm_coeff (n : ℕ) : AForm.coeff n = (A_int c11 n : ℂ) := by
  change (E2_11_int n : ℂ) + 8 * (c11 n : ℂ) = (A_int c11 n : ℂ)
  simp [A_int]

private lemma X4Form_coeff (n : ℕ) : X4Form.coeff n = (X4_rat_of c11 n : ℂ) := by
  have hAA : (AForm * AForm).coeff n = (cauchyZ (A_int c11) (A_int c11) n : ℂ) := by
    change ∑ j ∈ Finset.range (n + 1), AForm.coeff j * AForm.coeff (n - j) = _
    simp_rw [AForm_coeff, cauchyZ]
    push_cast; rfl
  have hAf : (AForm * f11Form).coeff n = (cauchyZ (A_int c11) c11 n : ℂ) := by
    change ∑ j ∈ Finset.range (n + 1), AForm.coeff j * f11Form.coeff (n - j) = _
    simp_rw [AForm_coeff]
    change ∑ j ∈ Finset.range (n + 1), (A_int c11 j : ℂ) * (c11 (n - j) : ℂ) = _
    simp [cauchyZ]
  have hff : (f11Form * f11Form).coeff n = (cauchyZ c11 c11 n : ℂ) := by
    change ∑ j ∈ Finset.range (n + 1), (c11 j : ℂ) * (c11 (n - j) : ℂ) = _
    simp [cauchyZ]
  change (1 / 50 : ℂ) * ((-3025 : ℂ) * E4Form.coeff n + (719950 : ℂ) * B2Form.coeff n +
    (123 : ℂ) * (AForm * AForm).coeff n + (-1 : ℂ) * ((3730 : ℂ) * (AForm * f11Form).coeff n) +
    (17850 : ℂ) * (f11Form * f11Form).coeff n) = _
  rw [B2Form_coeff, hAA, hAf, hff]
  dsimp [X4_rat_of, E4Form]
  push_cast
  ring

private lemma VForm_coeff (n : ℕ) : VForm.coeff n = (V_rat_of c11 n : ℂ) := by
  change (1 / 5 : ℂ) * (17 * (c11 n : ℂ) + (-1 : ℂ) * (E2_11_int n : ℂ)) = _
  dsimp [V_rat_of]
  push_cast
  ring

private lemma Y6Form_coeff (n : ℕ) : Y6Form.coeff n = (Y6_rat_of c11 n : ℂ) := by
  have hff : ∀ k, (f11Form * f11Form).coeff k = (cauchyZ c11 c11 k : ℂ) := by
    intro k
    change ∑ j ∈ Finset.range (k + 1), (c11 j : ℂ) * (c11 (k - j) : ℂ) = _
    simp [cauchyZ]
  have hfff : (M11Form.mul (f11Form * f11Form) f11Form).coeff n =
      (cauchyZ (cauchyZ c11 c11) c11 n : ℂ) := by
    change ∑ j ∈ Finset.range (n + 1), (f11Form * f11Form).coeff j * (c11 (n - j) : ℂ) = _
    simp_rw [hff, cauchyZ]
    push_cast; rfl
  have hVx : (M11Form.mul VForm (X4Form - (16 : ℂ) • (f11Form * f11Form))).coeff n =
      (cauchyQ (V_rat_of c11) (fun k => X4_rat_of c11 k - 16 * (cauchyZ c11 c11 k : ℚ)) n : ℂ) := by
    change ∑ j ∈ Finset.range (n + 1),
      VForm.coeff j * (X4Form.coeff (n - j) + (-1 : ℂ) * (16 * (f11Form * f11Form).coeff (n - j))) = _
    simp_rw [VForm_coeff, X4Form_coeff, hff, cauchyQ]
    push_cast
    refine Finset.sum_congr rfl fun j _ => by ring
  change (60 : ℂ) * (M11Form.mul (f11Form * f11Form) f11Form).coeff n +
    (M11Form.mul VForm (X4Form - (16 : ℂ) • (f11Form * f11Form))).coeff n = _
  rw [hfff, hVx]
  dsimp [Y6_rat_of]
  push_cast
  ring

private lemma mul_coeff_castQ {k₁ k₂ : ℕ} (F : M11Form k₁) (G : M11Form k₂)
    (a b : ℕ → ℚ) (ha : ∀ n, F.coeff n = (a n : ℂ)) (hb : ∀ n, G.coeff n = (b n : ℂ)) (n : ℕ) :
    (M11Form.mul F G).coeff n = (cauchyQ a b n : ℂ) := by
  change ∑ j ∈ Finset.range (n + 1), F.coeff j * G.coeff (n - j) = _
  simp_rw [ha, hb, cauchyQ]
  push_cast; rfl

def W12_diff : M11Form 6 :=
  let f2 := f11Form * f11Form
  let f3 := M11Form.mul f2 f11Form
  let f4 := f2 * f2
  let f6 := f3 * f3
  let x2 := X4Form * X4Form
  let x3 := M11Form.mul x2 X4Form
  (Y6Form * Y6Form + M11Form.mul Y6Form f3) -
    (x3 - M11Form.mul x2 f2 - (10 : ℂ) • M11Form.mul X4Form f4 - (20 : ℂ) • f6)

def W8_diff : M11Form 4 :=
  let f2 := f11Form * f11Form
  let f3 := M11Form.mul f2 f11Form
  (- (1 / 2 : ℂ)) • M11Form.rankinCohen X4Form f11Form -
    M11Form.mul f11Form ((2 : ℂ) • Y6Form + f3)

private lemma W12_diff_coeff (n : ℕ) : W12_diff.coeff n = (W12_rat_of c11 n : ℂ) := by
  have hf1 : ∀ k, f11Form.coeff k = ((c11 k : ℚ) : ℂ) := fun _ => rfl
  have hf2 := mul_coeff_castQ f11Form f11Form (fun k => (c11 k : ℚ)) (fun k => (c11 k : ℚ)) hf1 hf1
  have hf3 := mul_coeff_castQ _ f11Form _ (fun k => (c11 k : ℚ)) hf2 hf1
  have hf4 := mul_coeff_castQ _ _ _ _ hf2 hf2
  have hf6 := mul_coeff_castQ _ _ _ _ hf3 hf3
  have hx2 := mul_coeff_castQ X4Form X4Form _ _ X4Form_coeff X4Form_coeff
  have hx3 := mul_coeff_castQ _ X4Form _ _ hx2 X4Form_coeff
  have hy2 := mul_coeff_castQ Y6Form Y6Form _ _ Y6Form_coeff Y6Form_coeff
  have hyf3 := mul_coeff_castQ Y6Form _ _ _ Y6Form_coeff hf3
  have hx2f2 := mul_coeff_castQ _ _ _ _ hx2 hf2
  have hxf4 := mul_coeff_castQ X4Form _ _ _ X4Form_coeff hf4
  change (M11Form.mul Y6Form Y6Form).coeff n +
    (M11Form.mul Y6Form (M11Form.mul (M11Form.mul f11Form f11Form) f11Form)).coeff n +
    (-1 : ℂ) * ((M11Form.mul (M11Form.mul X4Form X4Form) X4Form).coeff n +
      (-1 : ℂ) * (M11Form.mul (M11Form.mul X4Form X4Form) (M11Form.mul f11Form f11Form)).coeff n +
      (-1 : ℂ) * ((10 : ℂ) * (M11Form.mul X4Form
        (M11Form.mul (M11Form.mul f11Form f11Form) (M11Form.mul f11Form f11Form))).coeff n) +
      (-1 : ℂ) * ((20 : ℂ) * (M11Form.mul (M11Form.mul (M11Form.mul f11Form f11Form) f11Form)
        (M11Form.mul (M11Form.mul f11Form f11Form) f11Form)).coeff n)) = _
  rw [hy2, hyf3, hx3, hx2f2, hxf4, hf6]
  dsimp [W12_rat_of]
  push_cast
  ring

private lemma W8_diff_coeff (n : ℕ) : W8_diff.coeff n = (W8_rat_of c11 n : ℂ) := by
  set cQ : ℕ → ℚ := fun k => (c11 k : ℚ) with hcQ
  have hf1 : ∀ k, f11Form.coeff k = (cQ k : ℂ) := fun _ => rfl
  have hf2 := mul_coeff_castQ f11Form f11Form cQ cQ hf1 hf1
  have hf3 := mul_coeff_castQ _ f11Form _ cQ hf2 hf1
  have hRC : ((- (1 / 2 : ℂ)) • M11Form.rankinCohen X4Form f11Form).coeff n =
      ((cauchyQ cQ (fun k => (k : ℚ) * X4_rat_of c11 k) n -
        2 * cauchyQ (X4_rat_of c11) (fun k => (k : ℚ) * cQ k) n : ℚ) : ℂ) := by
    change (- (1 / 2 : ℂ)) * ∑ j ∈ Finset.range (n + 1),
      ((2 * (2 : ℕ) : ℂ) * X4Form.coeff j * ((n - j : ℕ) : ℂ) * f11Form.coeff (n - j) -
        (2 * (1 : ℕ) : ℂ) * ((j : ℂ) * X4Form.coeff j) * f11Form.coeff (n - j)) = _
    simp_rw [X4Form_coeff, hf1]
    have hrev : (∑ j ∈ Finset.range (n + 1),
        (j : ℂ) * (X4_rat_of c11 j : ℂ) * (cQ (n - j) : ℂ)) =
        ∑ j ∈ Finset.range (n + 1),
          (cQ j : ℂ) * (((n - j : ℕ) : ℂ) * (X4_rat_of c11 (n - j) : ℂ)) := by
      rw [← Finset.sum_range_reflect
        (fun j : ℕ => (cQ j : ℂ) * (((n - j : ℕ) : ℂ) * (X4_rat_of c11 (n - j) : ℂ))) (n + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjn]
      ring
    dsimp [cauchyQ]
    push_cast
    rw [← hrev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hRHS : (M11Form.mul f11Form ((2 : ℂ) • Y6Form + M11Form.mul (f11Form * f11Form) f11Form)).coeff n =
      (cauchyQ cQ (fun k => 2 * Y6_rat_of c11 k + cauchyQ (cauchyQ cQ cQ) cQ k) n : ℂ) := by
    refine mul_coeff_castQ f11Form _ cQ _ hf1 (fun k => ?_) n
    change 2 * Y6Form.coeff k + (M11Form.mul (M11Form.mul f11Form f11Form) f11Form).coeff k = _
    rw [Y6Form_coeff, hf3]
    push_cast; rfl
  change ((- (1 / 2 : ℂ)) • M11Form.rankinCohen X4Form f11Form).coeff n +
    (-1 : ℂ) * (M11Form.mul f11Form ((2 : ℂ) • Y6Form + M11Form.mul (f11Form * f11Form) f11Form)).coeff n = _
  rw [hRC, hRHS]
  dsimp [W8_rat_of]
  rw [← hcQ]
  push_cast
  ring

private lemma rat_of_congr_small (f : (ℕ → ℤ) → ℕ → ℚ)
    (h : ∀ c₁ c₂, (∀ k ≤ 12, c₁ k = c₂ k) → ∀ n ≤ 12, f c₁ n = f c₂ n) : True := trivial

private lemma cauchyZ_congr {a₁ a₂ b₁ b₂ : ℕ → ℤ} {N : ℕ}
    (ha : ∀ k ≤ N, a₁ k = a₂ k) (hb : ∀ k ≤ N, b₁ k = b₂ k) {n : ℕ} (hn : n ≤ N) :
    cauchyZ a₁ b₁ n = cauchyZ a₂ b₂ n := by
  dsimp [cauchyZ]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ha j (by omega), hb (n - j) (by omega)]

private lemma cauchyQ_congr {a₁ a₂ b₁ b₂ : ℕ → ℚ} {N : ℕ}
    (ha : ∀ k ≤ N, a₁ k = a₂ k) (hb : ∀ k ≤ N, b₁ k = b₂ k) {n : ℕ} (hn : n ≤ N) :
    cauchyQ a₁ b₁ n = cauchyQ a₂ b₂ n := by
  dsimp [cauchyQ]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ha j (by omega), hb (n - j) (by omega)]

private lemma X4_rat_congr {n : ℕ} (hn : n ≤ 12) :
    X4_rat_of c11 n = X4_rat_of c11Small13 n := by
  have hc : ∀ k ≤ 12, c11 k = c11Small13 k := fun k hk => c11_eq_c11Small13 (by omega)
  have hA : ∀ k ≤ 12, A_int c11 k = A_int c11Small13 k := fun k hk => by
    simp [A_int, hc k hk]
  dsimp [X4_rat_of]
  rw [cauchyZ_congr hA hA hn, cauchyZ_congr hA hc hn, cauchyZ_congr hc hc hn]

private lemma Y6_rat_congr {n : ℕ} (hn : n ≤ 12) :
    Y6_rat_of c11 n = Y6_rat_of c11Small13 n := by
  have hc : ∀ k ≤ 12, c11 k = c11Small13 k := fun k hk => c11_eq_c11Small13 (by omega)
  have hcc : ∀ k ≤ 12, cauchyZ c11 c11 k = cauchyZ c11Small13 c11Small13 k :=
    fun k hk => cauchyZ_congr hc hc hk
  have hV : ∀ k ≤ 12, V_rat_of c11 k = V_rat_of c11Small13 k := fun k hk => by
    simp [V_rat_of, hc k hk]
  have hX : ∀ k ≤ 12, X4_rat_of c11 k - 16 * (cauchyZ c11 c11 k : ℚ) =
      X4_rat_of c11Small13 k - 16 * (cauchyZ c11Small13 c11Small13 k : ℚ) := fun k hk => by
    rw [X4_rat_congr hk, hcc k hk]
  dsimp [Y6_rat_of]
  rw [cauchyZ_congr hcc hc hn, cauchyQ_congr hV hX hn]

private lemma W12_rat_congr {n : ℕ} (hn : n ≤ 12) :
    W12_rat_of c11 n = W12_rat_of c11Small13 n := by
  have hc : ∀ k ≤ 12, (c11 k : ℚ) = (c11Small13 k : ℚ) := fun k hk => by
    exact_mod_cast c11_eq_c11Small13 (by omega)
  have hf2 : ∀ k ≤ 12, cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ)) k =
      cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ)) k :=
    fun k hk => cauchyQ_congr hc hc hk
  have hf3 : ∀ k ≤ 12, cauchyQ (cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ))) (fun j => (c11 j : ℚ)) k =
      cauchyQ (cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ))) (fun j => (c11Small13 j : ℚ)) k :=
    fun k hk => cauchyQ_congr hf2 hc hk
  have hf4 : ∀ k ≤ 12, cauchyQ (cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ)))
        (cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ))) k =
      cauchyQ (cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ)))
        (cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ))) k :=
    fun k hk => cauchyQ_congr hf2 hf2 hk
  have hx : ∀ k ≤ 12, X4_rat_of c11 k = X4_rat_of c11Small13 k := fun _ hk => X4_rat_congr hk
  have hy : ∀ k ≤ 12, Y6_rat_of c11 k = Y6_rat_of c11Small13 k := fun _ hk => Y6_rat_congr hk
  have hx2 : ∀ k ≤ 12, cauchyQ (X4_rat_of c11) (X4_rat_of c11) k =
      cauchyQ (X4_rat_of c11Small13) (X4_rat_of c11Small13) k :=
    fun k hk => cauchyQ_congr hx hx hk
  dsimp [W12_rat_of]
  rw [cauchyQ_congr hy hy hn, cauchyQ_congr hy hf3 hn, cauchyQ_congr hx2 hx hn,
    cauchyQ_congr hx2 hf2 hn, cauchyQ_congr hx hf4 hn, cauchyQ_congr hf3 hf3 hn]

private lemma W8_rat_congr {n : ℕ} (hn : n ≤ 8) :
    W8_rat_of c11 n = W8_rat_of c11Small13 n := by
  have hn12 : n ≤ 12 := by omega
  have hc : ∀ k ≤ 8, (c11 k : ℚ) = (c11Small13 k : ℚ) := fun k hk => by
    exact_mod_cast c11_eq_c11Small13 (by omega)
  have hx : ∀ k ≤ 8, X4_rat_of c11 k = X4_rat_of c11Small13 k := fun _ hk => X4_rat_congr (by omega)
  have hy : ∀ k ≤ 8, Y6_rat_of c11 k = Y6_rat_of c11Small13 k := fun _ hk => Y6_rat_congr (by omega)
  have hdx : ∀ k : ℕ, k ≤ 8 → (k : ℚ) * X4_rat_of c11 k = (k : ℚ) * X4_rat_of c11Small13 k :=
    fun k hk => by rw [hx k hk]
  have hdf : ∀ k : ℕ, k ≤ 8 → (k : ℚ) * (c11 k : ℚ) = (k : ℚ) * (c11Small13 k : ℚ) :=
    fun k hk => by rw [hc k hk]
  have hf2 : ∀ k ≤ 8, cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ)) k =
      cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ)) k :=
    fun k hk => cauchyQ_congr hc hc hk
  have hf3 : ∀ k ≤ 8, cauchyQ (cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ))) (fun j => (c11 j : ℚ)) k =
      cauchyQ (cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ))) (fun j => (c11Small13 j : ℚ)) k :=
    fun k hk => cauchyQ_congr hf2 hc hk
  have hrhs : ∀ k ≤ 8, 2 * Y6_rat_of c11 k +
        cauchyQ (cauchyQ (fun j => (c11 j : ℚ)) (fun j => (c11 j : ℚ))) (fun j => (c11 j : ℚ)) k =
      2 * Y6_rat_of c11Small13 k +
        cauchyQ (cauchyQ (fun j => (c11Small13 j : ℚ)) (fun j => (c11Small13 j : ℚ))) (fun j => (c11Small13 j : ℚ)) k :=
    fun k hk => by rw [hy k hk, hf3 k hk]
  dsimp [W8_rat_of]
  rw [cauchyQ_congr hc hdx hn, cauchyQ_congr hx hdf hn, cauchyQ_congr hc hrhs hn]

theorem W12_coeff_eq_zero : ∀ n : ℕ, W12_rat_of c11 n = 0 := by
  have hvan : ∀ n ≤ 2 * 6, W12_diff.coeff n = 0 := by
    intro n hn
    rw [W12_diff_coeff, W12_rat_congr (by omega), W12_rat_small_zero n (Finset.mem_range.mpr (by omega)), Rat.cast_zero]
  have hall := M11Form.eq_zero_of_coeff_vanish W12_diff hvan
  intro n
  have hn := hall n
  rw [W12_diff_coeff] at hn
  exact_mod_cast hn

theorem W8_coeff_eq_zero : ∀ n : ℕ, W8_rat_of c11 n = 0 := by
  have hvan : ∀ n ≤ 2 * 4, W8_diff.coeff n = 0 := by
    intro n hn
    rw [W8_diff_coeff, W8_rat_congr (by omega), W8_rat_small_zero n (Finset.mem_range.mpr (by omega)), Rat.cast_zero]
  have hall := M11Form.eq_zero_of_coeff_vanish W8_diff hvan
  intro n
  have hn := hall n
  rw [W8_diff_coeff] at hn
  exact_mod_cast hn

def F11_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (c11 n : ℚ)

def X4_ps : PowerSeries ℚ :=
  PowerSeries.mk (X4_rat_of c11)

def Y6_ps : PowerSeries ℚ :=
  PowerSeries.mk (Y6_rat_of c11)

private lemma coeff_mul_eq_cauchyQ (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) = cauchyQ (fun j => PowerSeries.coeff j f) (fun j => PowerSeries.coeff j g) n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rfl

private lemma coeff_C_two (j : ℕ) :
    PowerSeries.coeff j (2 : PowerSeries ℚ) = if j = 0 then (2 : ℚ) else 0 := by
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from rfl, PowerSeries.coeff_C]

private lemma coeff_C_ten (j : ℕ) :
    PowerSeries.coeff j (10 : PowerSeries ℚ) = if j = 0 then (10 : ℚ) else 0 := by
  rw [show (10 : PowerSeries ℚ) = PowerSeries.C (10 : ℚ) from rfl, PowerSeries.coeff_C]

private lemma coeff_C_twenty (j : ℕ) :
    PowerSeries.coeff j (20 : PowerSeries ℚ) = if j = 0 then (20 : ℚ) else 0 := by
  rw [show (20 : PowerSeries ℚ) = PowerSeries.C (20 : ℚ) from rfl, PowerSeries.coeff_C]

private lemma cauchyQ_single (r : ℚ) (a : ℕ → ℚ) (k : ℕ) :
    cauchyQ (fun j => if j = 0 then r else 0) a k = r * a k := by
  dsimp only [cauchyQ]
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, Nat.sub_zero]
  · intro j _ hj
    rw [if_neg hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by norm_num : (0 : ℕ) < k + 1)) h

private lemma cauchyQ_smul_left (r : ℚ) (a b : ℕ → ℚ) (n : ℕ) :
    cauchyQ (fun j => r * a j) b n = r * cauchyQ a b n := by
  dsimp only [cauchyQ]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem X0_11_weierstrass_ps :
    Y6_ps ^ 2 + Y6_ps * F11_ps ^ 3 =
      X4_ps ^ 3 - X4_ps ^ 2 * F11_ps ^ 2 - 10 * X4_ps * F11_ps ^ 4 - 20 * F11_ps ^ 6 := by
  ext n
  have hW := W12_coeff_eq_zero n
  rw [← sub_eq_zero]
  rw [← hW]
  have hp2 : ∀ p : PowerSeries ℚ, p ^ 2 = p * p := fun p => sq p
  have hp3 : ∀ p : PowerSeries ℚ, p ^ 3 = (p * p) * p := fun p => by ring
  have hp4 : ∀ p : PowerSeries ℚ, p ^ 4 = (p * p) * (p * p) := fun p => by ring
  have hp6 : ∀ p : PowerSeries ℚ, p ^ 6 = ((p * p) * p) * ((p * p) * p) := fun p => by ring
  rw [hp2 Y6_ps, hp3 F11_ps, hp3 X4_ps, hp2 X4_ps, hp2 F11_ps, hp4 F11_ps, hp6 F11_ps]
  simp only [map_sub, map_add, map_mul, PowerSeries.coeff_C_mul, coeff_mul_eq_cauchyQ]
  simp only [F11_ps, X4_ps, Y6_ps, PowerSeries.coeff_mk, W12_rat_of]
  simp only [coeff_C_ten, coeff_C_twenty, cauchyQ_single (10 : ℚ), cauchyQ_single (20 : ℚ),
    cauchyQ_smul_left]

theorem X0_11_diff_ps :
    F11_ps * (PowerSeries.X * PowerSeries.derivative ℚ X4_ps) -
      2 * X4_ps * (PowerSeries.X * PowerSeries.derivative ℚ F11_ps) =
      F11_ps * (2 * Y6_ps + F11_ps ^ 3) := by
  ext n
  have hW := W8_coeff_eq_zero n
  rw [← sub_eq_zero, ← hW]
  have hXderiv : ∀ (f : PowerSeries ℚ) (k : ℕ),
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ f) =
        (k : ℚ) * PowerSeries.coeff k f := by
    intro f k
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  have hp3 : F11_ps ^ 3 = (F11_ps * F11_ps) * F11_ps := by ring
  rw [hp3]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_mul_eq_cauchyQ, hXderiv]
  simp only [F11_ps, X4_ps, Y6_ps, PowerSeries.coeff_mk, W8_rat_of]
  simp only [coeff_C_two, cauchyQ_single (2 : ℚ), cauchyQ_smul_left]

end

end Imscribing.Millennium.TrilatticeBSD

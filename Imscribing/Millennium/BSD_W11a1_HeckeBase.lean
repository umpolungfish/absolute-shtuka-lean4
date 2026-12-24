import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSD11a1Fourier
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.BSD_W11a1_Modularity

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups BigOperators
open Filter Topology Complex Polynomial

/-! ## Section 1: `SL(2, ℤ)` Helpers and `Γ₀(11)` Coset Decomposition -/

lemma slDenom_eval_hecke (g : SL(2, ℤ)) (z : ℍ) :
    slDenom g z = ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) := by
  dsimp [slDenom]
  simp [ModularGroup.denom_apply]

lemma slDenom_ne_zero_hecke (g : SL(2, ℤ)) (z : ℍ) : slDenom g z ≠ 0 := by
  dsimp [slDenom]
  exact UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z

lemma sl_smul_coe_hecke (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℤ) : ℂ) * (z : ℂ) + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  simp [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul, UpperHalfPlane.num,
    UpperHalfPlane.denom, UpperHalfPlane.σ, hdet]

lemma sl_mul_smul_hecke (a b : SL(2, ℤ)) (z : ℍ) :
    (a * b) • z = a • (b • z) :=
  mul_smul a b z

private lemma sl_T_pow_entries (k : ℕ) :
    ((ModularGroup.T ^ k : SL(2, ℤ)) 0 0 : ℤ) = 1 ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 0 1 : ℤ) = (k : ℤ) ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 1 0 : ℤ) = 0 ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 1 1 : ℤ) = 1 := by
  have hT00 : (ModularGroup.T 0 0 : ℤ) = 1 := by decide
  have hT01 : (ModularGroup.T 0 1 : ℤ) = 1 := by decide
  have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
  have hT11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨h00, h01, h10, h11⟩
      rw [pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change ((↑(ModularGroup.T ^ k * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ _) = _
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11,
          hT00, hT01, hT10, hT11]
        push_cast
        try ring

lemma sl_T_pow_smul_hecke (k : ℕ) (z : ℍ) :
    ((ModularGroup.T ^ k • z : ℍ) : ℂ) = (z : ℂ) + (k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_smul, UpperHalfPlane.modular_T_smul]
      change ((1 : ℝ) + ((ModularGroup.T ^ k • z : ℍ) : ℂ)) = (z : ℂ) + ((k + 1 : ℕ) : ℂ)
      rw [ih]
      push_cast
      ring

lemma sl_T_inv_smul_hecke (z : ℍ) :
    ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - 1 := by
  have h := congrArg (fun w : ℍ => (w : ℂ)) (smul_inv_smul ModularGroup.T z)
  rw [UpperHalfPlane.modular_T_smul] at h
  change (1 : ℂ) + ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) at h
  linear_combination h

lemma sl_T_zpow_smul_hecke (n : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (z : ℂ) + (n : ℂ) := by
  cases n with
  | ofNat k =>
      simpa using sl_T_pow_smul_hecke k z
  | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      have hpow : ∀ m : ℕ, ((ModularGroup.T⁻¹ ^ m • z : ℍ) : ℂ) = (z : ℂ) - (m : ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', mul_smul, sl_T_inv_smul_hecke, ih]
            push_cast
            ring
      rw [hpow (k + 1)]
      push_cast
      ring

private def cosetRep (k : Fin 11) : SL(2, ℤ) :=
  ModularGroup.S * ModularGroup.T ^ (k : ℕ)

private def cosetRepInv (k : Fin 11) : SL(2, ℤ) :=
  ⟨!![(k : ℤ), 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma cosetRepInv_mul_cosetRep (k : Fin 11) :
    cosetRepInv k * cosetRep k = 1 := by
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  rcases sl_T_pow_entries k with ⟨hT00, hT01, hT10, hT11⟩
  have hCS : (cosetRepInv k : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -(k : ℤ); 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [cosetRepInv, Matrix.mul_apply, Fin.sum_univ_two, hS00, hS01, hS10, hS11]
  apply Subtype.ext
  change (cosetRepInv k : Matrix (Fin 2) (Fin 2) ℤ) *
      ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T ^ (k : ℕ) : SL(2, ℤ))) = 1
  have hTpow : ((ModularGroup.T ^ (k : ℕ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, (k : ℤ); 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hT00
    · exact hT01
    · exact hT10
    · exact hT11
  rw [← Matrix.mul_assoc, hCS, hTpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma gamma0_11_coset_decomp (δ : SL(2, ℤ)) :
    ∃ γ₀ : CongruenceSubgroup.Gamma0 11,
      δ = (γ₀ : SL(2, ℤ)) ∨ ∃ k : Fin 11, δ = (γ₀ : SL(2, ℤ)) * cosetRep k := by
  by_cases h11 : ((δ 1 0 : ℤ) : ZMod 11) = 0
  · exact ⟨⟨δ, CongruenceSubgroup.Gamma0_mem.mpr h11⟩, Or.inl rfl⟩
  · haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let kZ : ZMod 11 := (δ 1 1 : ZMod 11) * ((δ 1 0 : ℤ) : ZMod 11)⁻¹
    let k : Fin 11 := ⟨kZ.val, kZ.val_lt⟩
    let γ₀_mat : SL(2, ℤ) := δ * cosetRepInv k
    have hγ₀_mem : ((γ₀_mat 1 0 : ℤ) : ZMod 11) = 0 := by
      have hInv00 : (cosetRepInv k 0 0 : ℤ) = (k : ℤ) := rfl
      have hInv10 : (cosetRepInv k 1 0 : ℤ) = -1 := rfl
      change (((↑(δ * cosetRepInv k) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod 11) = 0
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hInv00, hInv10,
        Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
      have hkZ : ((k : ℤ) : ZMod 11) = kZ := by
        exact_mod_cast ZMod.natCast_zmod_val kZ
      rw [hkZ]
      dsimp [kZ]
      rw [mul_left_comm, mul_inv_cancel₀ h11, mul_one, mul_neg_one, add_neg_cancel]
    refine ⟨⟨γ₀_mat, CongruenceSubgroup.Gamma0_mem.mpr hγ₀_mem⟩, Or.inr ⟨k, ?_⟩⟩
    change δ = (δ * cosetRepInv k) * cosetRep k
    rw [mul_assoc, cosetRepInv_mul_cosetRep, mul_one]

/-! ## Section 2: `f11` Nonvanishing, Holomorphicity, and Maximum-Modulus Vanishing -/

private def mul11H (z : ℍ) : ℍ :=
  ⟨11 * (z : ℂ), by
    rw [← Complex.ofReal_ofNat 11, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos (by norm_num) z.im_pos⟩

theorem f11_ne_zero (z : ℍ) : f11 z ≠ 0 := by
  have heta1 : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have heta11 : ModularForm.eta (11 * (z : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (mul11H z).im_pos
  dsimp [f11]
  exact mul_ne_zero (pow_ne_zero 2 heta1) (pow_ne_zero 2 heta11)

def qOf (z : ℂ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * z)

lemma qOf_norm (z : ℂ) : ‖qOf z‖ = Real.exp (-2 * Real.pi * z.im) := by
  dsimp [qOf]
  rw [Complex.norm_exp]
  congr 1
  rw [mul_assoc, mul_assoc, Complex.mul_re, Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma qOf_mem_ball {z : ℂ} (hz : 0 < z.im) : qOf z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, qOf_norm, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

def f11C (z : ℂ) : ℂ := F11 (qOf z)

lemma f11C_eq (z : ℍ) : f11C (z : ℂ) = f11 z := by
  dsimp [f11C, qOf]
  simpa [Function.Periodic.qParam] using (f11_eq_F11 z).symm

lemma f11C_differentiableOn :
    DifferentiableOn ℂ f11C {z : ℂ | 0 < z.im} := by
  have hq : Differentiable ℂ qOf :=
    (differentiable_id.const_mul (2 * ↑Real.pi * Complex.I)).cexp
  intro z hz
  exact (F11_differentiableOn (qOf z) (qOf_mem_ball hz)).comp z
    hq.differentiableAt.differentiableWithinAt (fun _ hw => qOf_mem_ball hw)

lemma f11C_ne_zero {z : ℂ} (hz : 0 < z.im) : f11C z ≠ 0 := by
  change f11C ((⟨z, hz⟩ : ℍ) : ℂ) ≠ 0
  rw [f11C_eq]
  exact f11_ne_zero ⟨z, hz⟩

/-- Maximum-Modulus Vanishing Theorem for weight-0 `Γ₀(11)`-invariant holomorphic
functions on `ℍ` that tend to `0` at both cusps `∞` and `0`. -/
theorem gamma0_11_cusp_vanishing_zero
    (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      h (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = h (z : ℂ))
    (hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖h (z : ℂ)‖ < ε)
    (hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖h ((ModularGroup.S • z : ℍ) : ℂ)‖ < ε) :
    ∀ z : ℍ, h (z : ℂ) = 0 := by
  classical
  intro z₀
  by_contra hz₀
  set ε : ℝ := ‖h (z₀ : ℂ)‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hz₀)
  obtain ⟨Y₁, hY₁⟩ := hinf ε hε
  obtain ⟨Y₂, hY₂⟩ := hzero ε hε
  let Y : ℝ := max 1 (max Y₁ Y₂)
  have hY1 : Y₁ ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hY2 : Y₂ ≤ Y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hY_ge1 : 1 ≤ Y := le_max_left _ _
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.ofReal_im, Complex.mul_im,
      zero_mul, add_zero, Complex.ofReal_re]
    change 0 < x.im at hx
    change 0 < y.im at hy
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  let toC : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let B : Set ℂ := toC '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) Y)
  have hB_compact : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image htoC_cont
  have hB_mem : ∀ w ∈ B, w.re ∈ Set.Icc (0 : ℝ) 1 ∧ w.im ∈ Set.Icc (1 / 2 : ℝ) Y := by
    rintro w ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hre : (toC (x, y)).re = x := by simp [toC]
    have him : (toC (x, y)).im = y := by simp [toC]
    rw [hre, him]
    exact ⟨hx, hy⟩
  have hB_sub_U : B ⊆ U := by
    intro w hw
    change 0 < w.im
    linarith [(hB_mem w hw).2.1]
  have hI_mem_B : Complex.I ∈ B := by
    refine ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, hY_ge1⟩⟩, ?_⟩
    simp [toC]
  let R : Finset SL(2, ℤ) := insert 1 (Finset.univ.image cosetRep)
  let rMob (r : SL(2, ℤ)) (w : ℂ) : ℂ :=
    (((r 0 0 : ℤ) : ℂ) * w + ((r 0 1 : ℤ) : ℂ)) /
      (((r 1 0 : ℤ) : ℂ) * w + ((r 1 1 : ℤ) : ℂ))
  have hrMob_eq : ∀ (r : SL(2, ℤ)) (w : ℍ), rMob r (w : ℂ) = ((r • w : ℍ) : ℂ) :=
    fun r w => (sl_smul_coe_hecke r w).symm
  have hrMob_cont : ∀ r ∈ R, ContinuousOn (rMob r) B := by
    intro r _
    refine ContinuousOn.div
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_
    intro w hw
    have hwU : 0 < w.im := hB_sub_U hw
    have hden := slDenom_ne_zero_hecke r ⟨w, hwU⟩
    rwa [slDenom_eval_hecke] at hden
  let K : Set ℂ := ⋃ r ∈ R, rMob r '' B
  have hK_compact : IsCompact K :=
    R.finite_toSet.isCompact_biUnion fun r hr => hB_compact.image_of_continuousOn (hrMob_cont r hr)
  have hK_ne : K.Nonempty := by
    refine ⟨Complex.I, Set.mem_iUnion₂.mpr ⟨1, Finset.mem_insert_self 1 _, ?_⟩⟩
    refine ⟨Complex.I, hI_mem_B, ?_⟩
    change rMob 1 ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I
    rw [hrMob_eq, one_smul]
    rfl
  have hK_sub_U : K ⊆ U := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨r, _, w, hwB, rfl⟩
    change rMob r ((⟨w, hB_sub_U hwB⟩ : ℍ) : ℂ) ∈ U
    rw [hrMob_eq]
    exact (r • ⟨w, hB_sub_U hwB⟩ : ℍ).im_pos
  have hReduce : ∀ z : ℍ, (∃ w' ∈ K, h (z : ℂ) = h w') ∨ ‖h (z : ℂ)‖ < ε := by
    intro z
    obtain ⟨δ, hδ_im, _⟩ := ModularGroup.exists_one_half_le_im_smul_and_norm_denom_le z
    let u : ℍ := δ • z
    let n : ℤ := -⌊u.re⌋
    let w : ℍ := ModularGroup.T ^ n • u
    have hw_im : w.im = u.im := by
      have hc := congrArg Complex.im (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_im, Complex.intCast_im, add_zero] at hc
      exact hc
    have hw_re_ge : 0 ≤ w.re := by
      have hc := congrArg Complex.re (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_re, Complex.intCast_re] at hc
      change w.re = u.re + (n : ℝ) at hc
      dsimp [n] at hc
      push_cast at hc
      linarith [Int.floor_le u.re]
    have hw_re_le : w.re ≤ 1 := by
      have hc := congrArg Complex.re (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_re, Complex.intCast_re] at hc
      change w.re = u.re + (n : ℝ) at hc
      dsimp [n] at hc
      push_cast at hc
      linarith [Int.lt_floor_add_one u.re]
    have hw_im_half : 1 / 2 ≤ w.im := hw_im.symm ▸ hδ_im
    have hw_eq : w = (ModularGroup.T ^ n * δ) • z := by
      dsimp [w, u]
      exact (mul_smul (ModularGroup.T ^ n) δ z).symm
    have hz_eq : z = (ModularGroup.T ^ n * δ)⁻¹ • w := by
      rw [hw_eq]
      exact (inv_smul_smul (ModularGroup.T ^ n * δ) z).symm
    obtain ⟨γ₀, hγ₀⟩ := gamma0_11_coset_decomp (ModularGroup.T ^ n * δ)⁻¹
    by_cases hw_big : Y ≤ w.im
    · right
      rcases hγ₀ with hγ₁ | ⟨k, hγ₁⟩
      · have hzw : h (z : ℂ) = h (w : ℂ) := by
          rw [hz_eq, hγ₁]
          exact hinv γ₀ w
        rw [hzw]
        exact hY₁ w (le_trans hY1 hw_big)
      · have hzw : h (z : ℂ) = h ((cosetRep k • w : ℍ) : ℂ) := by
          rw [hz_eq, hγ₁]
          have hmul : (↑γ₀ * cosetRep k) • w = (↑γ₀ : SL(2, ℤ)) • (cosetRep k • w) :=
            mul_smul (↑γ₀ : SL(2, ℤ)) (cosetRep k) w
          rw [hmul]
          exact hinv γ₀ (cosetRep k • w)
        rw [hzw]
        have hcos : cosetRep k • w = ModularGroup.S • (ModularGroup.T ^ (k : ℕ) • w) := by
          dsimp [cosetRep]
          exact mul_smul ModularGroup.S (ModularGroup.T ^ (k : ℕ)) w
        rw [hcos]
        have hTk_im : (ModularGroup.T ^ (k : ℕ) • w).im = w.im := by
          have hc := congrArg Complex.im (sl_T_pow_smul_hecke k w)
          rw [Complex.add_im, Complex.natCast_im, add_zero] at hc
          exact hc
        exact hY₂ (ModularGroup.T ^ (k : ℕ) • w) (le_trans hY2 (hTk_im.symm ▸ hw_big))
    · left
      have hw_le_Y : w.im ≤ Y := le_of_not_ge hw_big
      have hwB : (w : ℂ) ∈ B := by
        refine ⟨(w.re, w.im), ⟨⟨hw_re_ge, hw_re_le⟩, ⟨hw_im_half, hw_le_Y⟩⟩, ?_⟩
        apply Complex.ext <;> simp [toC]
      rcases hγ₀ with hγ₁ | ⟨k, hγ₁⟩
      · refine ⟨(w : ℂ), Set.mem_iUnion₂.mpr ⟨1, Finset.mem_insert_self 1 _, ?_⟩, ?_⟩
        · refine ⟨(w : ℂ), hwB, ?_⟩
          rw [hrMob_eq, one_smul]
        · rw [hz_eq, hγ₁]
          exact hinv γ₀ w
      · refine ⟨((cosetRep k • w : ℍ) : ℂ),
          Set.mem_iUnion₂.mpr ⟨cosetRep k,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩,
          ?_⟩
        · exact ⟨(w : ℂ), hwB, hrMob_eq (cosetRep k) w⟩
        · rw [hz_eq, hγ₁]
          have hmul : (↑γ₀ * cosetRep k) • w = (↑γ₀ : SL(2, ℤ)) • (cosetRep k • w) :=
            mul_smul (↑γ₀ : SL(2, ℤ)) (cosetRep k) w
          rw [hmul]
          exact hinv γ₀ (cosetRep k • w)
  have hcont : ContinuousOn (fun z => ‖h z‖) K :=
    continuous_norm.comp_continuousOn (hd.continuousOn.mono hK_sub_U)
  obtain ⟨c, hcK, hcMax⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  have hhc_gt : ε < ‖h c‖ := by
    rcases hReduce z₀ with ⟨w₀, hw₀K, hw₀⟩ | hlt
    · have hle : ‖h w₀‖ ≤ ‖h c‖ := hcMax hw₀K
      rw [← hw₀] at hle
      dsimp [ε] at *
      linarith
    · exfalso
      dsimp [ε] at hlt
      have hpos : 0 < ‖h (z₀ : ℂ)‖ := norm_pos_iff.mpr hz₀
      linarith
  have hmax : IsMaxOn (norm ∘ h) U c := by
    intro x hx
    rcases hReduce ⟨x, hx⟩ with ⟨w', hw'K, hxw'⟩ | hlt
    · change ‖h x‖ ≤ ‖h c‖
      have hx' : h ((⟨x, hx⟩ : ℍ) : ℂ) = h w' := hxw'
      change h x = h w' at hx'
      rw [hx']
      exact hcMax hw'K
    · change ‖h x‖ ≤ ‖h c‖
      have hx' : ‖h ((⟨x, hx⟩ : ℍ) : ℂ)‖ < ε := hlt
      change ‖h x‖ < ε at hx'
      linarith
  have hconst : Set.EqOn h (Function.const ℂ (h c)) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open hd (hK_sub_U hcK) hmax
  let zY : ℍ := ⟨(Y : ℂ) * Complex.I, by
    change 0 < ((Y : ℂ) * Complex.I).im
    simp [Complex.mul_im]
    linarith⟩
  have hzY_im : Y ≤ zY.im := by
    change Y ≤ ((Y : ℂ) * Complex.I).im
    simp [Complex.mul_im]
  have hzY_lt : ‖h (zY : ℂ)‖ < ε := hY₁ zY (le_trans hY1 hzY_im)
  have hzY_eq : h (zY : ℂ) = h c := hconst zY.im_pos
  rw [hzY_eq] at hzY_lt
  linarith

/-! ## Section 3: Fourier Growth Bounds, Power-Series Uniqueness, and `c11 11 = 1` -/

lemma c11_exp_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖(c11 n : ℂ)‖ ≤ B * 2 ^ n := by
  have hs : Summable (fun n : ℕ => (c11 n : ℂ) * (1 / 2 : ℂ) ^ n) :=
    (F11_hasSum (q := (1 / 2 : ℂ)) (by norm_num [Metric.mem_ball])).summable
  have ht : Tendsto (fun n : ℕ => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let B0 : ℝ := Finset.sum (Finset.range N) (fun n => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖)
  refine ⟨max B0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n => ?_⟩
  have hterm : ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖ ≤ max B0 1 := by
    by_cases hn : n < N
    · exact le_trans
        (Finset.single_le_sum (f := fun n => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn))
        (le_max_left B0 1)
    · have h1 := hN n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1.le (le_max_right _ _)
  rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hterm
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    ‖(c11 n : ℂ)‖ = ‖(c11 n : ℂ)‖ * (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ max B0 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hterm h2n.le

lemma f11C_sub_qOf_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, ‖qOf (z : ℂ)‖ ≤ 1 / 4 →
      ‖f11C (z : ℂ) - qOf (z : ℂ)‖ ≤ C * ‖qOf (z : ℂ)‖ ^ 2 := by
  obtain ⟨B, hB_pos, hB⟩ := c11_exp_bound
  refine ⟨8 * B, by positivity, fun z hz => ?_⟩
  have hq_ball : qOf (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := qOf_mem_ball z.im_pos
  have hsum := (F11_hasSum hq_ball).summable
  have htsum : f11C (z : ℂ) = ∑' n : ℕ, (c11 n : ℂ) * (qOf (z : ℂ)) ^ n :=
    (F11_hasSum hq_ball).tsum_eq.symm
  rw [htsum, ← hsum.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, (c11 i : ℂ) * (qOf (z : ℂ)) ^ i = qOf (z : ℂ) := by
    simp [Finset.sum_range_succ, c11_zero, c11_one]
  rw [h01, add_sub_cancel_left]
  have htail_sum : Summable (fun k : ℕ => B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) := by
    have hq_lt : 2 * ‖qOf (z : ℂ)‖ < 1 := by linarith
    have hg : Summable (fun k : ℕ => (2 * ‖qOf (z : ℂ)‖) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    simpa [pow_add, mul_assoc] using (hg.mul_right ((2 * ‖qOf (z : ℂ)‖) ^ 2)).mul_left B
  have hterm_le : ∀ k : ℕ, ‖(c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
      B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2) := by
    intro k
    rw [norm_mul, norm_pow, mul_pow]
    calc
      ‖(c11 (k + 2) : ℂ)‖ * ‖qOf (z : ℂ)‖ ^ (k + 2)
          ≤ (B * 2 ^ (k + 2)) * ‖qOf (z : ℂ)‖ ^ (k + 2) :=
            mul_le_mul_of_nonneg_right (hB (k + 2)) (by positivity)
      _ = B * (2 ^ (k + 2) * ‖qOf (z : ℂ)‖ ^ (k + 2)) := by ring
  have hbound :
      ‖∑' k : ℕ, (c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
        ∑' k : ℕ, B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2) :=
    (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum)).trans
      (Summable.tsum_le_tsum hterm_le
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum) htail_sum)
  have hgeom :
      (∑' k : ℕ, B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k := by
    have hEq : (fun k : ℕ => B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        fun k : ℕ => (B * (2 * ‖qOf (z : ℂ)‖) ^ 2) * (2 * ‖qOf (z : ℂ)‖) ^ k := by
      funext k; ring
    rw [hEq, tsum_mul_left]
  have htsum_geom : ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * ‖qOf (z : ℂ)‖ := by linarith
    have h2 : (1 - 2 * ‖qOf (z : ℂ)‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) h1
    linarith [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
  calc
    ‖∑' k : ℕ, (c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖
        ≤ B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k :=
          hbound.trans_eq hgeom
    _ ≤ B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left htsum_geom (by positivity)
    _ = 8 * B * ‖qOf (z : ℂ)‖ ^ 2 := by ring

lemma f11C_norm_ge_half_qOf :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ z : ℍ, Y₀ ≤ z.im → (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ ≤ ‖f11C (z : ℂ)‖ := by
  obtain ⟨C, hC_pos, hC⟩ := f11C_sub_qOf_le
  let δ : ℝ := min (1 / 4) (1 / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let Y₀ : ℝ := max 1 (-Real.log δ / (2 * Real.pi))
  refine ⟨Y₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz => ?_⟩
  have hz_log : -Real.log δ / (2 * Real.pi) ≤ z.im :=
    le_trans (le_max_right _ _) hz
  have hq_le_δ : ‖qOf (z : ℂ)‖ ≤ δ := by
    rw [qOf_norm, ← Real.exp_log hδ_pos]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hmul : -Real.log δ ≤ 2 * Real.pi * z.im := (div_le_iff₀' hpi).mp hz_log
    have him : (z : ℂ).im = z.im := rfl
    rw [him]
    linarith
  have hq_le_quarter : ‖qOf (z : ℂ)‖ ≤ 1 / 4 := hq_le_δ.trans (min_le_left _ _)
  have hq_le_inv2C : ‖qOf (z : ℂ)‖ ≤ 1 / (2 * C) := hq_le_δ.trans (min_le_right _ _)
  have hsub := hC z hq_le_quarter
  have hC_sq : C * ‖qOf (z : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ := by
    calc
      C * ‖qOf (z : ℂ)‖ ^ 2 = (C * ‖qOf (z : ℂ)‖) * ‖qOf (z : ℂ)‖ := by ring
      _ ≤ (C * (1 / (2 * C))) * ‖qOf (z : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_inv2C hC_pos.le) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ := by field_simp [hC_pos.ne']
  have htri := norm_sub_norm_le (qOf (z : ℂ)) (f11C (z : ℂ))
  rw [norm_sub_rev] at htri
  linarith

theorem eq_zero_of_tsum_ball_eq_zero (d : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun k : ℕ => d k * q ^ k))
    (hzero : ∀ q ∈ Metric.ball (0 : ℂ) 1, ∑' k : ℕ, d k * q ^ k = 0) :
    ∀ m : ℕ, d m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hm
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by norm_num [Metric.mem_ball]
    have hs_half : Summable (fun k : ℕ => d k * (1 / 2 : ℂ) ^ k) := hsum _ hhalf
    have hs_tail : Summable (fun j : ℕ => ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j) := by
      have hs1 : Summable (fun j : ℕ => ‖d (j + (m + 1)) * (1 / 2 : ℂ) ^ (j + (m + 1))‖) :=
        ((summable_nat_add_iff (m + 1)).mpr hs_half).norm
      have hpow : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hs2 := hs1.mul_right (((1 / 2 : ℝ) ^ (m + 1))⁻¹)
      refine hs2.congr fun j => ?_
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_add,
        mul_assoc, mul_assoc, mul_inv_cancel₀ hpow, mul_one, add_assoc]
    let M : ℝ := ∑' j : ℕ, ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (by positivity)
    let r : ℝ := min (1 / 2) (‖d m‖ / (2 * (M + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (norm_pos_iff.mpr hm) (by linarith))
    have hr_le : r ≤ 1 / 2 := min_le_left _ _
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      linarith
    have hz := hzero (r : ℂ) hr_ball
    have hsr := hsum (r : ℂ) hr_ball
    rw [← hsr.sum_add_tsum_nat_add m] at hz
    have hpref : ∑ i ∈ Finset.range m, d i * (r : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
    rw [hpref, zero_add] at hz
    have hsr_m : Summable (fun k : ℕ => d (k + m) * (r : ℂ) ^ (k + m)) :=
      (summable_nat_add_iff m).mpr hsr
    rw [← hsr_m.sum_add_tsum_nat_add 1] at hz
    simp only [Finset.sum_range_one, zero_add] at hz
    have htail_r :
        (∑' j : ℕ, d (j + 1 + m) * (r : ℂ) ^ (j + 1 + m)) =
          (r : ℂ) ^ m * ((r : ℂ) * ∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j) := by
      have hEq : (fun j : ℕ => d (j + 1 + m) * (r : ℂ) ^ (j + 1 + m)) =
          fun j : ℕ => (r : ℂ) ^ m * ((r : ℂ) * (d (j + m + 1) * (r : ℂ) ^ j)) := by
        funext j
        have h1 : j + 1 + m = j + m + 1 := by omega
        have h2 : (r : ℂ) ^ (j + m + 1) = (r : ℂ) ^ (m + 1 + j) := by congr 1; omega
        rw [h1, h2, pow_add, pow_add]
        ring
      rw [hEq, tsum_mul_left, tsum_mul_left]
    rw [htail_r, mul_comm (d m), ← mul_add] at hz
    have hr_ne : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hdm_eq : d m = -((r : ℂ) * ∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hr_ne)
    have htail_le : ‖∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j‖ ≤ M := by
      have hterm_le : ∀ j : ℕ, ‖d (j + m + 1) * (r : ℂ) ^ j‖ ≤ ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j := by
        intro j
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le j) (norm_nonneg _)
      have hs_r : Summable (fun j : ℕ => ‖d (j + m + 1) * (r : ℂ) ^ j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs_tail
      exact (norm_tsum_le_tsum_norm hs_r).trans (Summable.tsum_le_tsum hterm_le hs_r hs_tail)
    have hnorm_dm : ‖d m‖ ≤ r * M := by
      rw [hdm_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left htail_le hr_pos.le
    have hr_le2 : r ≤ ‖d m‖ / (2 * (M + 1)) := min_le_right _ _
    have hlt : r * M < ‖d m‖ := by
      calc
        r * M ≤ (‖d m‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hr_le2 hM_nonneg
        _ < ‖d m‖ := by
          have hM1 : 0 < 2 * (M + 1) := by linarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]
          have hdm_pos : 0 < ‖d m‖ := norm_pos_iff.mpr hm
          nlinarith
    linarith

private lemma coeff_mul_one_sub_X_pow' (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - if m ≤ k then P.coeff (k - m) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul]
  split_ifs with hmk
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 =
          P.coeff (k - m) := by
      rw [Finset.sum_eq_single (k - m, m)]
      · simp
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_X_pow, if_neg (fun hxm => hne (Prod.ext (by omega) hxm)), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmk)) hnot
    rw [hsum]
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [hsum, sub_zero]

private lemma coeff_mul_one_sub_X_pow_sq' (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m) * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - 2 * (if m ≤ k then P.coeff (k - m) else 0) +
        (if 2 * m ≤ k then P.coeff (k - 2 * m) else 0) := by
  rw [coeff_mul_one_sub_X_pow', coeff_mul_one_sub_X_pow']
  split_ifs with h1 h2
  · rw [coeff_mul_one_sub_X_pow', if_pos (by omega), show k - m - m = k - 2 * m from by omega]; ring
  · rw [coeff_mul_one_sub_X_pow', if_neg (by omega)]; ring
  · omega
  · ring

private lemma poly11_coeff_step' (P : Polynomial ℤ) {k m : ℕ} (hkm : k < m) :
    (P * (1 - Polynomial.X ^ m)).coeff k = P.coeff k := by
  rw [coeff_mul_one_sub_X_pow', if_neg (by omega), sub_zero]

private lemma poly11_succ_hecke (N : ℕ) :
    poly11 (N + 1) =
      poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
        (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
  dsimp [poly11]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

private def stepSmall11 (f : ℕ → ℤ) (m k : ℕ) : ℤ :=
  f k - 2 * (if m ≤ k then f (k - m) else 0) + (if 2 * m ≤ k then f (k - 2 * m) else 0)

private def poly11Small11 : ℕ → ℕ → ℤ
  | 0, k => if k = 1 then 1 else 0
  | 1, k => stepSmall11 (stepSmall11 (poly11Small11 0) 1) 11 k
  | N + 2, k => stepSmall11 (poly11Small11 (N + 1)) (N + 2) k

private lemma poly11_zero_coeff_all (k : ℕ) :
    (poly11 0).coeff k = poly11Small11 0 k := by
  have h0 : poly11 0 = Polynomial.X := by simp [poly11]
  rw [h0, Polynomial.coeff_X]
  by_cases hk1 : k = 1 <;> simp [poly11Small11, hk1, eq_comm]

private lemma poly11_one_coeff_all (k : ℕ) :
    (poly11 1).coeff k = poly11Small11 1 k := by
  rw [poly11_succ_hecke 0]
  have hstep : ∀ j : ℕ,
      (poly11 0 * (1 - Polynomial.X ^ 1) * (1 - Polynomial.X ^ 1)).coeff j =
        stepSmall11 (poly11Small11 0) 1 j := by
    intro j
    rw [coeff_mul_one_sub_X_pow_sq']
    dsimp [stepSmall11]
    rw [poly11_zero_coeff_all j]
    congr 1
    · congr 1
      split_ifs with h1
      · rw [poly11_zero_coeff_all (j - 1)]
      · rfl
    · split_ifs with h2
      · rw [poly11_zero_coeff_all (j - 2)]
      · rfl
  rw [show (0 + 1 : ℕ) = 1 by rfl, mul_one, coeff_mul_one_sub_X_pow_sq']
  change stepSmall11 (fun j => (poly11 0 * (1 - Polynomial.X ^ 1) * (1 - Polynomial.X ^ 1)).coeff j) 11 k =
    stepSmall11 (stepSmall11 (poly11Small11 0) 1) 11 k
  simp only [hstep]

private lemma poly11_coeff_eq_small11 (N : ℕ) :
    ∀ k : ℕ, k ≤ 11 → (poly11 N).coeff k = poly11Small11 N k := by
  induction N with
  | zero => intro k _; exact poly11_zero_coeff_all k
  | succ N ih =>
      intro k hk
      cases N with
      | zero => exact poly11_one_coeff_all k
      | succ M =>
          have hk11 : k < 11 * (M + 2) := by omega
          rw [poly11_succ_hecke (M + 1), poly11_coeff_step' _ hk11, poly11_coeff_step' _ hk11,
            coeff_mul_one_sub_X_pow_sq']
          dsimp [poly11Small11, stepSmall11]
          rw [ih k hk]
          congr 1
          · congr 1
            split_ifs with h1'
            · rw [ih (k - (M + 2)) (by omega)]
            · rfl
          · split_ifs with h2'
            · rw [ih (k - 2 * (M + 2)) (by omega)]
            · rfl

theorem c11_eleven : c11 11 = 1 := by
  rw [← poly11_coeff_eq_c11 (N := 11) le_rfl, poly11_coeff_eq_small11 11 11 le_rfl]
  decide

/-! ## Section 4: Unconditional `U₁₁` and `T_p` Hecke Eigenform Relations on `f11` / `c11` -/

private def heckeInfPt (p : ℕ) [NeZero p] (z : ℍ) : ℍ :=
  ⟨(p : ℂ) * (z : ℂ), by
    rw [← Complex.ofReal_natCast p, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) z.im_pos⟩

def heckeDivPt (p : ℕ) [NeZero p] (j : ℤ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + (j : ℂ)) / (p : ℂ), by
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast p, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.add_im, Complex.intCast_im, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos z.im_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos p)))⟩

private lemma S_smul_coe_hecke (w : ℍ) :
    ((ModularGroup.S • w : ℍ) : ℂ) = -(w : ℂ)⁻¹ := by
  rw [sl_smul_coe_hecke]
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  rw [hS00, hS01, hS10, hS11]
  simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add, one_mul, add_zero]
  have hw_ne : (w : ℂ) ≠ 0 := fun h => w.im_pos.ne' (by simpa using congrArg Complex.im h)
  field_simp [hw_ne]

private lemma mobius_div_p (p a b c' d z j s u : ℂ)
    (hp : p ≠ 0) (hD : 11 * c' * z + d ≠ 0)
    (hu : p * u = b + j * d - (a + 11 * j * c') * s) :
    ((a * z + b) / (11 * c' * z + d) + j) / p =
      ((a + 11 * j * c') * ((z + s) / p) + u) /
        ((11 * p * c') * ((z + s) / p) + (d - 11 * c' * s)) := by
  have hden : (11 * p * c') * ((z + s) / p) + (d - 11 * c' * s) = 11 * c' * z + d := by
    calc (11 * p * c') * ((z + s) / p) + (d - 11 * c' * s)
        = (11 * c' * (z + s)) * (p / p) + (d - 11 * c' * s) := by ring
      _ = 11 * c' * (z + s) + (d - 11 * c' * s) := by rw [div_self hp, mul_one]
      _ = 11 * c' * z + d := by ring
  have hnum : (a + 11 * j * c') * ((z + s) / p) + u =
      ((a * z + b) + j * (11 * c' * z + d)) / p := by
    apply mul_left_cancel₀ hp
    calc p * ((a + 11 * j * c') * ((z + s) / p) + u)
        = (a + 11 * j * c') * (z + s) * (p / p) + p * u := by ring
      _ = (a + 11 * j * c') * (z + s) + (b + j * d - (a + 11 * j * c') * s) := by
          rw [div_self hp, mul_one, hu]
      _ = (a * z + b) + j * (11 * c' * z + d) := by ring
      _ = p * (((a * z + b) + j * (11 * c' * z + d)) / p) := (mul_div_cancel₀ _ hp).symm
  rw [hden, hnum, div_add' _ _ _ hD]
  ring

private lemma mobius_inf_ndvd (p a b c' d z j' m : ℂ)
    (hp : p ≠ 0) (hm : p * m = d - 11 * c' * j') :
    p * ((a * z + b) / (11 * c' * z + d)) =
      (p * a * ((z + j') / p) + (b - a * j')) / (11 * c' * ((z + j') / p) + m) := by
  have hden : 11 * c' * ((z + j') / p) + m = (11 * c' * z + d) / p := by
    apply mul_left_cancel₀ hp
    calc p * (11 * c' * ((z + j') / p) + m)
        = 11 * c' * (z + j') * (p / p) + p * m := by ring
      _ = 11 * c' * (z + j') + (d - 11 * c' * j') := by rw [div_self hp, mul_one, hm]
      _ = 11 * c' * z + d := by ring
      _ = p * ((11 * c' * z + d) / p) := (mul_div_cancel₀ _ hp).symm
  have hnum : p * a * ((z + j') / p) + (b - a * j') = a * z + b := by
    calc p * a * ((z + j') / p) + (b - a * j')
        = a * (z + j') * (p / p) + (b - a * j') := by ring
      _ = a * (z + j') + (b - a * j') := by rw [div_self hp, mul_one]
      _ = a * z + b := by ring
  rw [hden, hnum, div_div_eq_mul_div]
  ring

private lemma mobius_div_dvd (p a b c' d z j r : ℂ)
    (hp : p ≠ 0) (hD : 11 * c' * z + d ≠ 0) (hr : p * r = a + 11 * j * c') :
    ((a * z + b) / (11 * c' * z + d) + j) / p =
      (r * (p * z) + (b + j * d)) / (11 * c' * (p * z) + p * d) := by
  have hden : 11 * c' * (p * z) + p * d = p * (11 * c' * z + d) := by ring
  have hnum : r * (p * z) + (b + j * d) = (a * z + b) + j * (11 * c' * z + d) := by
    calc r * (p * z) + (b + j * d)
        = (p * r) * z + (b + j * d) := by ring
      _ = (a + 11 * j * c') * z + (b + j * d) := by rw [hr]
      _ = (a * z + b) + j * (11 * c' * z + d) := by ring
  rw [hden, hnum, div_add' _ _ _ hD, div_div, mul_comm (11 * c' * z + d) p]

private lemma f11_S_div11 (z : ℍ) :
    f11 (ModularGroup.S • z) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * f11 (heckeDivPt 11 0 z) := by
  rw [f11_S z]
  congr 2
  apply UpperHalfPlane.ext
  change (z : ℂ) / 11 = ((z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)
  simp

private lemma f11_T_inv_pow (n : ℕ) (w : ℍ) :
    f11 (ModularGroup.T⁻¹ ^ n • w) = f11 w := by
  have hinv : ∀ u : ℍ, f11 (ModularGroup.T⁻¹ • u) = f11 u := fun u => by
    have h := f11_T_invariant (ModularGroup.T⁻¹ • u)
    rw [smul_inv_smul] at h
    exact h.symm
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hinv, ih]

private lemma f11_T_zpow (m : ℤ) (z : ℍ) :
    f11 (ModularGroup.T ^ m • z) = f11 z := by
  cases m with
  | ofNat k =>
      rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, f11_T_invariant, ih]
  | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      exact f11_T_inv_pow (k + 1) z

private lemma root_of_unity_sum (p : ℕ) [NeZero p] (n : ℕ) :
    (∑ j : Fin p, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ))) =
      if p ∣ n then (p : ℂ) else 0 := by
  have hp : 0 < p := NeZero.pos p
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)) = ζ ^ j := by
    intro j
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_eq :
      (∑ j : Fin p, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ))) =
        ∑ j ∈ Finset.range p, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    exact Finset.sum_congr rfl fun j _ => hpow j
  rw [hsum_eq]
  have hζp : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have harg : (p : ℂ) * (2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hpC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  by_cases hdiv : p ∣ n
  · rw [if_pos hdiv]
    rcases hdiv with ⟨m, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have harg : 2 * ↑Real.pi * Complex.I * ((p * m : ℕ) : ℂ) / (p : ℂ) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hpC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hζ1]
  · rw [if_neg hdiv]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * ↑Real.pi * Complex.I * ((n : ℂ) / (p : ℂ))
            = 2 * ↑Real.pi * Complex.I * (n : ℂ) / (p : ℂ) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
          _ = 2 * ↑Real.pi * Complex.I * (k : ℂ) := by ring
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hnC : (n : ℂ) = (p : ℂ) * (k : ℂ) := ((div_eq_iff hpC).mp hq).trans (mul_comm _ _)
      have hnR : (n : ℝ) = (p : ℝ) * (k : ℝ) := by
        have := congrArg Complex.re hnC
        simpa using this
      have hnZ : (n : ℤ) = (p : ℤ) * k := by exact_mod_cast hnR
      exact hdiv (Int.natCast_dvd.mp ⟨k, hnZ⟩)
    rw [geom_sum_eq hζ_ne1 p, hζp, sub_self, zero_div]

private lemma hecke_div_hasSum (p : ℕ) [NeZero p] (z : ℍ) :
    HasSum (fun m : ℕ => (c11 (p * m) : ℂ) * (qOf (z : ℂ)) ^ m)
      (((p : ℂ)⁻¹) * ∑ j : Fin p, f11 (heckeDivPt p (j : ℤ) z)) := by
  have hp : 0 < p := NeZero.pos p
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hj_has : ∀ j : Fin p,
      HasSum (fun n : ℕ =>
        (c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n *
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ)))
        (f11 (heckeDivPt p (j : ℤ) z)) := by
    intro j
    refine (f11_hasSum (heckeDivPt p (j : ℤ) z)).congr_fun fun n => ?_
    have hqParam : Function.Periodic.qParam 1 ((heckeDivPt p (j : ℤ) z : ℍ) : ℂ) =
        qOf ((z : ℂ) / (p : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (j : ℂ) / (p : ℂ)) := by
      unfold Function.Periodic.qParam qOf heckeDivPt
      rw [← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_one, div_one]
      push_cast; ring
    rw [hqParam, mul_pow, ← mul_assoc]
    congr 1
    rw [← Complex.exp_nat_mul]
    congr 2
    ring
  have hsum_fintype := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin p))) => hj_has j
  have hscaled := hsum_fintype.mul_left ((p : ℂ)⁻¹)
  have hcongr :
      HasSum (fun n : ℕ =>
        if p ∣ n then (c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n else 0)
        (((p : ℂ)⁻¹) * ∑ j : Fin p, f11 (heckeDivPt p (j : ℤ) z)) := by
    refine hscaled.congr_fun fun n => Eq.symm ?_
    calc
      (p : ℂ)⁻¹ * ∑ j : Fin p,
          (c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n *
            Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ))
          = (p : ℂ)⁻¹ * ((c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n *
              ∑ j : Fin p, Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (p : ℂ))) := by
            rw [← Finset.mul_sum]
      _ = (p : ℂ)⁻¹ * ((c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n *
            (if p ∣ n then (p : ℂ) else 0)) := by
            rw [root_of_unity_sum p n]
      _ = if p ∣ n then (c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n else 0 := by
            split_ifs with hdiv
            · rw [mul_comm ((c11 n : ℂ) * _), ← mul_assoc, inv_mul_cancel₀ hpC, one_mul]
            · simp
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  have hrange : ∀ n ∉ Set.range (fun m : ℕ => p * m),
      (if p ∣ n then (c11 n : ℂ) * (qOf ((z : ℂ) / (p : ℂ))) ^ n else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  have hreidx := (hinj.hasSum_iff hrange).mpr hcongr
  refine hreidx.congr_fun fun m => ?_
  dsimp [Function.comp_def]
  rw [if_pos ⟨m, rfl⟩]
  congr 1
  dsimp [qOf]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hpC]

private lemma hecke_inf_hasSum (p : ℕ) [NeZero p] (z : ℍ) :
    HasSum (fun m : ℕ =>
      (if p ∣ m then (p : ℂ) * (c11 (m / p) : ℂ) else 0) * (qOf (z : ℂ)) ^ m)
      ((p : ℂ) * f11 (heckeInfPt p z)) := by
  have hp : 0 < p := NeZero.pos p
  have hbase := (f11_hasSum (heckeInfPt p z)).mul_left (p : ℂ)
  have hbase' : HasSum (fun k : ℕ => ((p : ℂ) * (c11 k : ℂ)) * (qOf (z : ℂ)) ^ (p * k))
      ((p : ℂ) * f11 (heckeInfPt p z)) := by
    refine hbase.congr_fun fun k => ?_
    have hqParam : Function.Periodic.qParam 1 ((heckeInfPt p z : ℍ) : ℂ) = qOf (z : ℂ) ^ p := by
      unfold Function.Periodic.qParam qOf heckeInfPt
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [Complex.ofReal_one, div_one]
      ring
    rw [hqParam, ← pow_mul]
    ring
  have hinj : Function.Injective (fun k : ℕ => p * k) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  have hrange : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      (if p ∣ m then (p : ℂ) * (c11 (m / p) : ℂ) else 0) * (qOf (z : ℂ)) ^ m = 0 := by
    intro m hm
    rw [if_neg, zero_mul]
    rintro ⟨k, rfl⟩
    exact hm ⟨k, rfl⟩
  rw [← hinj.hasSum_iff hrange]
  refine hbase'.congr_fun fun k => ?_
  dsimp [Function.comp_def]
  rw [if_pos ⟨k, rfl⟩, Nat.mul_div_right k hp]

private lemma series_tail_sq_bound (d : ℕ → ℂ)
    (hd0 : d 0 = 0) (hd1 : d 1 = 0)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖d n‖ ≤ A * r ^ n) :
    ∃ Y₁ C₁ : ℝ, 0 < Y₁ ∧ 0 < C₁ ∧
      ∀ z : ℍ, Y₁ ≤ z.im →
        ∀ S : ℂ, HasSum (fun n : ℕ => d n * (qOf (z : ℂ)) ^ n) S →
          ‖S‖ ≤ C₁ * ‖qOf (z : ℂ)‖ ^ 2 := by
  let δ : ℝ := 1 / (2 * (r + 1))
  have hδ_pos : 0 < δ := by positivity
  let Y₁ : ℝ := max 1 (-Real.log δ / (2 * Real.pi))
  refine ⟨Y₁, 2 * A * (r + 1) ^ 2, lt_of_lt_of_le one_pos (le_max_left _ _), by positivity, ?_⟩
  intro z hz S hS
  have hz_log : -Real.log δ / (2 * Real.pi) ≤ z.im := le_trans (le_max_right _ _) hz
  have hq_le : ‖qOf (z : ℂ)‖ ≤ δ := by
    rw [qOf_norm, ← Real.exp_log hδ_pos]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hmul : -Real.log δ ≤ 2 * Real.pi * z.im := (div_le_iff₀' hpi).mp hz_log
    have him : (z : ℂ).im = z.im := rfl
    rw [him]
    linarith
  have hr1_pos : 0 < r + 1 := by linarith
  have hq_r : (r + 1) * ‖qOf (z : ℂ)‖ ≤ 1 / 2 := by
    calc (r + 1) * ‖qOf (z : ℂ)‖ ≤ (r + 1) * δ := mul_le_mul_of_nonneg_left hq_le hr1_pos.le
      _ = 1 / 2 := by dsimp [δ]; field_simp [hr1_pos.ne']
  have htail_sum : Summable (fun k : ℕ => A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2)) := by
    have hg : Summable (fun k : ℕ => ((r + 1) * ‖qOf (z : ℂ)‖) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    simpa [pow_add, mul_assoc] using (hg.mul_right (((r + 1) * ‖qOf (z : ℂ)‖) ^ 2)).mul_left A
  have hterm_le : ∀ k : ℕ, ‖d (k + 2) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
      A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2) := by
    intro k
    rw [norm_mul, norm_pow]
    have hpow_le : r ^ (k + 2) ≤ (r + 1) ^ (k + 2) := pow_le_pow_left₀ hr.le (by linarith) _
    calc ‖d (k + 2)‖ * ‖qOf (z : ℂ)‖ ^ (k + 2)
        ≤ (A * r ^ (k + 2)) * ‖qOf (z : ℂ)‖ ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (hbd (k + 2)) (by positivity)
      _ ≤ (A * (r + 1) ^ (k + 2)) * ‖qOf (z : ℂ)‖ ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hA.le) (by positivity)
      _ = A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2) := by
          rw [mul_assoc, ← mul_pow]
  have htsum_eq : S = ∑' k : ℕ, d (k + 2) * (qOf (z : ℂ)) ^ (k + 2) := by
    have h01 : ∑ i ∈ Finset.range 2, d i * (qOf (z : ℂ)) ^ i = 0 := by
      simp [Finset.sum_range_succ, hd0, hd1]
    have hS' := hS.tsum_eq.symm
    rw [← hS.summable.sum_add_tsum_nat_add 2, h01, zero_add] at hS'
    simpa [add_comm] using hS'
  have hbound :
      ‖∑' k : ℕ, d (k + 2) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
        ∑' k : ℕ, A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2) :=
    (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum)).trans
      (Summable.tsum_le_tsum hterm_le
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum) htail_sum)
  have hgeom :
      (∑' k : ℕ, A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, ((r + 1) * ‖qOf (z : ℂ)‖) ^ k := by
    have hEq : (fun k : ℕ => A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        fun k : ℕ => (A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ 2) * ((r + 1) * ‖qOf (z : ℂ)‖) ^ k := by
      funext k; rw [pow_add]; ring
    rw [hEq, tsum_mul_left]
  have htsum_geom : ∑' k : ℕ, ((r + 1) * ‖qOf (z : ℂ)‖) ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have h1 : (1 / 2 : ℝ) ≤ 1 - (r + 1) * ‖qOf (z : ℂ)‖ := by linarith
    have h2 : (1 - (r + 1) * ‖qOf (z : ℂ)‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) h1
    linarith [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
  rw [htsum_eq]
  calc
    ‖∑' k : ℕ, d (k + 2) * (qOf (z : ℂ)) ^ (k + 2)‖
        ≤ A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, ((r + 1) * ‖qOf (z : ℂ)‖) ^ k :=
          hbound.trans_eq hgeom
    _ ≤ A * ((r + 1) * ‖qOf (z : ℂ)‖) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left htsum_geom (by positivity)
    _ = 2 * A * (r + 1) ^ 2 * ‖qOf (z : ℂ)‖ ^ 2 := by ring

/-! ### Part 4A: `U₁₁ f₁₁ = f₁₁` and `c11 (11 ^ k) = 1` -/

noncomputable def U11_f11 (z : ℍ) : ℂ :=
  ((11 : ℂ)⁻¹) * ∑ j : Fin 11, f11 (heckeDivPt 11 (j : ℤ) z)

private noncomputable def U11_f11C (z : ℂ) : ℂ :=
  ((11 : ℂ)⁻¹) * ∑ j : Fin 11, f11C ((z + (j : ℂ)) / 11)

private lemma U11_f11C_eq (z : ℍ) : U11_f11C (z : ℂ) = U11_f11 z := by
  dsimp [U11_f11C, U11_f11]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change f11C ((heckeDivPt 11 (j : ℤ) z : ℍ) : ℂ) = f11 (heckeDivPt 11 (j : ℤ) z)
  exact f11C_eq _

private lemma U11_f11C_differentiableOn :
    DifferentiableOn ℂ U11_f11C {z : ℂ | 0 < z.im} := by
  have hterm : ∀ j : Fin 11,
      DifferentiableOn ℂ (fun z : ℂ => f11C ((z + (j : ℂ)) / 11)) {z : ℂ | 0 < z.im} := by
    intro j
    have hlin : Differentiable ℂ (fun z : ℂ => (z + (j : ℂ)) / 11) :=
      (differentiable_id.add_const _).div_const _
    refine f11C_differentiableOn.comp hlin.differentiableOn fun z hz => ?_
    change 0 < ((z + (j : ℂ)) / 11).im
    rw [div_eq_mul_inv, ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos hz (by positivity)
  have hsum_finset : ∀ s : Finset (Fin 11),
      DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ s, f11C ((z + (j : ℂ)) / 11)) {z : ℂ | 0 < z.im} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (differentiableOn_const (0 : ℂ))
    | @insert a s ha ih =>
        have hEq : (fun z : ℂ => ∑ j ∈ insert a s, f11C ((z + (j : ℂ)) / 11)) =
            fun z : ℂ => f11C ((z + (a : ℂ)) / 11) + ∑ j ∈ s, f11C ((z + (j : ℂ)) / 11) := by
          funext z; exact Finset.sum_insert ha
        rw [hEq]
        exact (hterm a).add ih
  exact (hsum_finset Finset.univ).const_mul ((11 : ℂ)⁻¹)

private lemma U11_f11_Gamma0 (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    U11_f11 ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * U11_f11 z := by
  have hc0 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 11) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp γ.2
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hc0
  let a : ℤ := (γ : SL(2, ℤ)) 0 0
  let b : ℤ := (γ : SL(2, ℤ)) 0 1
  let d : ℤ := (γ : SL(2, ℤ)) 1 1
  have hdet : a * d - b * (11 * c') = 1 := by
    have h := (γ : SL(2, ℤ)).2
    rw [Matrix.det_fin_two] at h
    change a * d - b * ((γ : SL(2, ℤ)) 1 0) = 1 at h
    rw [hc'] at h
    exact h
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hd_mod : (d : ZMod 11) ≠ 0 := by
    intro h0
    have h1 := congrArg (Int.cast (R := ZMod 11)) hdet
    push_cast at h1
    rw [h0, mul_zero, show (11 : ZMod 11) = 0 from rfl, zero_mul, mul_zero, sub_zero] at h1
    exact zero_ne_one h1
  let σ : Fin 11 → Fin 11 := fun j =>
    ⟨((d : ZMod 11) * ((b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11))).val, ZMod.val_lt _⟩
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ hj
    have hval : ((d : ZMod 11) * ((b : ZMod 11) + ((j₁ : ℤ) : ZMod 11) * (d : ZMod 11))).val =
        ((d : ZMod 11) * ((b : ZMod 11) + ((j₂ : ℤ) : ZMod 11) * (d : ZMod 11))).val :=
      congrArg Fin.val hj
    have hv : (d : ZMod 11) * ((b : ZMod 11) + ((j₁ : ℤ) : ZMod 11) * (d : ZMod 11)) =
        (d : ZMod 11) * ((b : ZMod 11) + ((j₂ : ℤ) : ZMod 11) * (d : ZMod 11)) := by
      rw [← ZMod.natCast_zmod_val ((d : ZMod 11) * ((b : ZMod 11) + ((j₁ : ℤ) : ZMod 11) * (d : ZMod 11))),
        ← ZMod.natCast_zmod_val ((d : ZMod 11) * ((b : ZMod 11) + ((j₂ : ℤ) : ZMod 11) * (d : ZMod 11))),
        hval]
    have h2 : (b : ZMod 11) + ((j₁ : ℤ) : ZMod 11) * (d : ZMod 11) =
        (b : ZMod 11) + ((j₂ : ℤ) : ZMod 11) * (d : ZMod 11) :=
      mul_left_cancel₀ hd_mod hv
    have h3 : ((j₁ : ℤ) : ZMod 11) * (d : ZMod 11) = ((j₂ : ℤ) : ZMod 11) * (d : ZMod 11) :=
      add_left_cancel h2
    have h4 : ((j₁ : ℕ) : ZMod 11) = ((j₂ : ℕ) : ZMod 11) := by
      have h3' := mul_right_cancel₀ hd_mod h3
      simpa using h3'
    have h5 := congrArg ZMod.val h4
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h5
    exact Fin.ext h5
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hterm : ∀ j : Fin 11,
      f11 (heckeDivPt 11 (j : ℤ) ((γ : SL(2, ℤ)) • z)) =
        slDenom (γ : SL(2, ℤ)) z ^ 2 * f11 (heckeDivPt 11 (σ j : ℤ) z) := by
    intro j
    have hj'_mod : (11 : ℤ) ∣ b + (j : ℤ) * d - a * (σ j : ℤ) := by
      rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hσ_z : ((σ j : ℤ) : ZMod 11) =
          (d : ZMod 11) * ((b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11)) := by
        have hv := ZMod.natCast_zmod_val
          ((d : ZMod 11) * ((b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11)))
        change (((σ j).val : ℕ) : ZMod 11) = _ at hv
        rw [show ((σ j : ℤ) : ZMod 11) = (((σ j).val : ℕ) : ZMod 11) from Int.cast_natCast _, hv]
      have had : (a : ZMod 11) * (d : ZMod 11) = 1 := by
        have h1 := congrArg (Int.cast (R := ZMod 11)) hdet
        push_cast at h1
        rw [show (11 : ZMod 11) = 0 from rfl, zero_mul, mul_zero, sub_zero] at h1
        exact h1
      rw [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, hσ_z]
      calc (b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11) -
            (a : ZMod 11) * ((d : ZMod 11) * ((b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11)))
          = (b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11) -
              ((a : ZMod 11) * (d : ZMod 11)) * ((b : ZMod 11) + ((j : ℤ) : ZMod 11) * (d : ZMod 11)) := by ring
        _ = 0 := by rw [had, one_mul, sub_self]
    let m : ℤ := (b + (j : ℤ) * d - a * (σ j : ℤ)) / 11
    have hm : 11 * m = b + (j : ℤ) * d - a * (σ j : ℤ) := Int.mul_ediv_cancel' hj'_mod
    let γj : SL(2, ℤ) :=
      ⟨!![a + 11 * (j : ℤ) * c', m - (j : ℤ) * c' * (σ j : ℤ);
          121 * c', d - 11 * c' * (σ j : ℤ)], by
        rw [Matrix.det_fin_two]
        change (a + 11 * (j : ℤ) * c') * (d - 11 * c' * (σ j : ℤ)) -
          (m - (j : ℤ) * c' * (σ j : ℤ)) * (121 * c') = 1
        linear_combination hdet - 11 * c' * hm⟩
    have hγj_mem : γj ∈ CongruenceSubgroup.Gamma0 11 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      change ((121 * c' : ℤ) : ZMod 11) = 0
      push_cast
      rw [show (121 : ZMod 11) = 0 from rfl, zero_mul]
    let w : ℍ := heckeDivPt 11 (σ j : ℤ) z
    have hden_γ_ne : ((11 * c' : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
      have h1 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) z
      rw [slDenom_eval_hecke] at h1
      change (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 at h1
      rwa [hc'] at h1
    have hden_γ_ne' : (11 : ℂ) * (c' : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
      push_cast at hden_γ_ne; exact hden_γ_ne
    have hden_γj_eq : slDenom γj w = slDenom (γ : SL(2, ℤ)) z := by
      rw [slDenom_eval_hecke, slDenom_eval_hecke]
      change ((121 * c' : ℤ) : ℂ) * (((z : ℂ) + ((σ j : ℤ) : ℂ)) / 11) +
          ((d - 11 * c' * (σ j : ℤ) : ℤ) : ℂ) =
        (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
      rw [hc']
      push_cast
      ring
    have hu : (11 : ℂ) * ((m : ℂ) - ((j : ℕ) : ℂ) * (c' : ℂ) * ((σ j : ℕ) : ℂ)) =
        (b : ℂ) + ((j : ℕ) : ℂ) * (d : ℂ) -
          ((a : ℂ) + 11 * ((j : ℕ) : ℂ) * (c' : ℂ)) * ((σ j : ℕ) : ℂ) := by
      have hmC : ((11 * m : ℤ) : ℂ) = ((b + (j : ℤ) * d - a * (σ j : ℤ) : ℤ) : ℂ) :=
        congrArg Int.cast hm
      push_cast at hmC
      linear_combination hmC
    have hpt : heckeDivPt 11 (j : ℤ) ((γ : SL(2, ℤ)) • z) = γj • w := by
      apply UpperHalfPlane.ext
      rw [sl_smul_coe_hecke]
      dsimp only [heckeDivPt, w]
      rw [sl_smul_coe_hecke]
      change (((((a : ℂ) * (z : ℂ) + (b : ℂ)) / (((γ : SL(2, ℤ)) 1 0 : ℤ) * (z : ℂ) + (d : ℂ))) +
          ((j : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)) =
        (((a + 11 * (j : ℤ) * c' : ℤ) : ℂ) * (((z : ℂ) + ((σ j : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)) +
          ((m - (j : ℤ) * c' * (σ j : ℤ) : ℤ) : ℂ)) /
        (((121 * c' : ℤ) : ℂ) * (((z : ℂ) + ((σ j : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)) +
          ((d - 11 * c' * (σ j : ℤ) : ℤ) : ℂ))
      rw [hc']
      push_cast
      rw [show (121 : ℂ) * (c' : ℂ) = 11 * 11 * (c' : ℂ) by ring]
      exact mobius_div_p 11 (a : ℂ) (b : ℂ) (c' : ℂ) (d : ℂ) (z : ℂ)
        ((j : ℕ) : ℂ) ((σ j : ℕ) : ℂ)
        ((m : ℂ) - ((j : ℕ) : ℂ) * (c' : ℂ) * ((σ j : ℕ) : ℂ))
        (by norm_num) hden_γ_ne' hu
    rw [hpt, f11_Gamma0 ⟨γj, hγj_mem⟩ w, hden_γj_eq]
  have hsum_eq :
      (∑ j : Fin 11, f11 (heckeDivPt 11 (j : ℤ) ((γ : SL(2, ℤ)) • z))) =
        ∑ j : Fin 11, slDenom (γ : SL(2, ℤ)) z ^ 2 * f11 (heckeDivPt 11 (σ j : ℤ) z) :=
    Finset.sum_congr rfl fun j _ => hterm j
  have hperm :
      (∑ j : Fin 11, f11 (heckeDivPt 11 (σ j : ℤ) z)) =
        ∑ k : Fin 11, f11 (heckeDivPt 11 (k : ℤ) z) :=
    Fintype.sum_equiv e (fun j => f11 (heckeDivPt 11 (e j : ℤ) z))
      (fun k => f11 (heckeDivPt 11 (k : ℤ) z)) (fun _ => rfl)
  unfold U11_f11
  rw [hsum_eq, ← Finset.mul_sum, hperm]
  ring

private lemma U11_f11_S (z : ℍ) :
    U11_f11 (ModularGroup.S • z) - f11 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * (U11_f11 z - f11 z) := by
  have hz_ne : (z : ℂ) ≠ 0 := fun h => z.im_pos.ne' (by simpa using congrArg Complex.im h)
  have h0 : heckeDivPt 11 0 (ModularGroup.S • z) =
      ModularGroup.S • heckeInfPt 11 z := by
    apply UpperHalfPlane.ext
    rw [S_smul_coe_hecke]
    dsimp only [heckeDivPt, heckeInfPt]
    rw [S_smul_coe_hecke]
    change (-(z : ℂ)⁻¹ + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ) = -(((11 : ℕ) : ℂ) * (z : ℂ))⁻¹
    push_cast
    field_simp [hz_ne] <;> ring
  have hf0 : f11 (heckeDivPt 11 0 (ModularGroup.S • z)) =
      -11 * (z : ℂ) ^ 2 * f11 z := by
    rw [h0, f11_S_div11]
    have hdiv_inf : heckeDivPt 11 0 (heckeInfPt 11 z) = z := by
      apply UpperHalfPlane.ext
      change (((11 : ℕ) : ℂ) * (z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ) = (z : ℂ)
      push_cast; ring
    rw [hdiv_inf]
    change -(1 / 11 : ℂ) * ((11 : ℂ) * (z : ℂ)) ^ 2 * f11 z = -11 * (z : ℂ) ^ 2 * f11 z
    ring
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h11_ne0 : ∀ j : Fin 10, ((j.1 + 1 : ℕ) : ZMod 11) ≠ 0 := fun j h0' => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((j.1 + 1 : ℕ) : ℤ) 11).mp (by simpa using h0')
    omega
  have ha0_aux : ∀ j : Fin 10,
      0 < (-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹)).val := fun j => by
    have ha0 : -(((j.1 + 1 : ℕ) : ZMod 11)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (h11_ne0 j))
    exact Nat.pos_of_ne_zero fun hv => ha0 (by
      have := ZMod.natCast_zmod_val (-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹))
      rw [hv, Nat.cast_zero] at this
      exact this.symm)
  let σnz : Fin 10 → Fin 10 := fun j =>
    ⟨(-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹)).val - 1, by
      have hpos := ha0_aux j
      have hlt : (-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹)).val < 11 := ZMod.val_lt _
      omega⟩
  have hσnz_inj : Function.Injective σnz := by
    intro j₁ j₂ hj
    have hval1 : (σnz j₁).1 + 1 = (-(((j₁.1 + 1 : ℕ) : ZMod 11)⁻¹)).val := by
      dsimp [σnz]; have := ha0_aux j₁; omega
    have hval2 : (σnz j₂).1 + 1 = (-(((j₂.1 + 1 : ℕ) : ZMod 11)⁻¹)).val := by
      dsimp [σnz]; have := ha0_aux j₂; omega
    have hveq : (-(((j₁.1 + 1 : ℕ) : ZMod 11)⁻¹)).val =
        (-(((j₂.1 + 1 : ℕ) : ZMod 11)⁻¹)).val := by
      rw [← hval1, ← hval2, congrArg Fin.val hj]
    have hzeq : -(((j₁.1 + 1 : ℕ) : ZMod 11)⁻¹) = -(((j₂.1 + 1 : ℕ) : ZMod 11)⁻¹) := by
      have h1 := ZMod.natCast_zmod_val (-(((j₁.1 + 1 : ℕ) : ZMod 11)⁻¹))
      have h2 := ZMod.natCast_zmod_val (-(((j₂.1 + 1 : ℕ) : ZMod 11)⁻¹))
      rw [← h1, ← h2, hveq]
    have hjz : ((j₁.1 + 1 : ℕ) : ZMod 11) = ((j₂.1 + 1 : ℕ) : ZMod 11) :=
      inv_injective (neg_injective hzeq)
    have hvalj := congrArg ZMod.val hjz
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvalj
    exact Fin.ext (by omega)
  let enz := Equiv.ofBijective σnz (Finite.injective_iff_bijective.mp hσnz_inj)
  have hnz : ∀ j : Fin 10,
      f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z)) =
        (z : ℂ) ^ 2 * f11 (heckeDivPt 11 (((σnz j).1 + 1 : ℕ) : ℤ) z) := by
    intro j
    let a : ℤ := ((σnz j).1 + 1 : ℕ)
    let jj : ℤ := (j.1 + 1 : ℕ)
    have ha_mod : (11 : ℤ) ∣ a * jj + 1 := by
      rw [show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have ha_z : (a : ZMod 11) = -(((j.1 + 1 : ℕ) : ZMod 11)⁻¹) := by
        have hpos := ha0_aux j
        have hval : (a : ℤ) = (-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹)).val := by
          dsimp [a, σnz]; omega
        push_cast; rw [hval]
        exact_mod_cast ZMod.natCast_zmod_val (-(((j.1 + 1 : ℕ) : ZMod 11)⁻¹))
      push_cast
      rw [ha_z, show (jj : ZMod 11) = ((j.1 + 1 : ℕ) : ZMod 11) from Int.cast_natCast _,
        neg_mul, inv_mul_cancel₀ (h11_ne0 j), neg_add_cancel]
    let b' : ℤ := -(a * jj + 1) / 11
    have hb' : 11 * b' = -(a * jj + 1) := Int.mul_ediv_cancel' (dvd_neg.mpr ha_mod)
    let γ : SL(2, ℤ) :=
      ⟨!![-jj, -b'; -11, a], by
        rw [Matrix.det_fin_two]
        change (-jj) * a - (-b') * (-11) = 1
        linarith [hb']⟩
    have hγ_mem : γ ∈ CongruenceSubgroup.Gamma0 11 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (-11) 11).mpr ⟨-1, rfl⟩
    let w : ℍ := heckeDivPt 11 a z
    have hden_eq : slDenom γ w = -(z : ℂ) := by
      rw [slDenom_eval_hecke]
      change ((-11 : ℤ) : ℂ) * (((z : ℂ) + (a : ℂ)) / ((11 : ℕ) : ℂ)) + (a : ℂ) = -(z : ℂ)
      push_cast; ring
    have hb'C : (b' : ℂ) = (-(a : ℂ) * (jj : ℂ) - 1) / 11 := by
      apply mul_left_cancel₀ (by norm_num : (11 : ℂ) ≠ 0)
      calc (11 : ℂ) * (b' : ℂ) = -(a : ℂ) * (jj : ℂ) - 1 := by exact_mod_cast hb'
        _ = (11 : ℂ) * ((-(a : ℂ) * (jj : ℂ) - 1) / 11) := by ring
    have hpt : heckeDivPt 11 jj (ModularGroup.S • z) = γ • w := by
      apply UpperHalfPlane.ext
      rw [sl_smul_coe_hecke]
      dsimp only [heckeDivPt, w]
      rw [S_smul_coe_hecke]
      change (-(z : ℂ)⁻¹ + (jj : ℂ)) / ((11 : ℕ) : ℂ) =
        (((-jj : ℤ) : ℂ) * (((z : ℂ) + (a : ℂ)) / ((11 : ℕ) : ℂ)) + ((-b' : ℤ) : ℂ)) /
        (((-11 : ℤ) : ℂ) * (((z : ℂ) + (a : ℂ)) / ((11 : ℕ) : ℂ)) + (a : ℂ))
      have hden_rhs : (((-11 : ℤ) : ℂ) * (((z : ℂ) + (a : ℂ)) / ((11 : ℕ) : ℂ)) + (a : ℂ)) =
          -(z : ℂ) := by
        push_cast; ring
      rw [hden_rhs]
      push_cast
      rw [hb'C]
      field_simp [hz_ne]
      ring
    rw [hpt, f11_Gamma0 ⟨γ, hγ_mem⟩ w, hden_eq, neg_sq]
  have hsplit : ∀ g : Fin 11 → ℂ,
      ∑ j : Fin 11, g j = g 0 + ∑ j : Fin 10, g ⟨j.1 + 1, by omega⟩ := fun g =>
    (Fin.sum_univ_succ g).trans (by congr 1)
  have hperm :
      (∑ j : Fin 10, f11 (heckeDivPt 11 (((σnz j).1 + 1 : ℕ) : ℤ) z)) =
        ∑ j : Fin 10, f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) z) :=
    Fintype.sum_equiv enz
      (fun j => f11 (heckeDivPt 11 (((enz j).1 + 1 : ℕ) : ℤ) z))
      (fun j => f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) z)) (fun _ => rfl)
  have hsum_nz :
      (∑ j : Fin 10, f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z))) =
        (z : ℂ) ^ 2 * ∑ j : Fin 10, f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) z) := by
    have h1 :
        (∑ j : Fin 10, f11 (heckeDivPt 11 ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z))) =
          ∑ j : Fin 10, (z : ℂ) ^ 2 * f11 (heckeDivPt 11 (((σnz j).1 + 1 : ℕ) : ℤ) z) :=
      Finset.sum_congr rfl fun j _ => hnz j
    rw [h1, ← Finset.mul_sum, hperm]
  have hS1 := hsplit (fun j => f11 (heckeDivPt 11 (j : ℤ) (ModularGroup.S • z)))
  have hS2 := hsplit (fun j => f11 (heckeDivPt 11 (j : ℤ) z))
  unfold U11_f11
  rw [hS1, hS2]
  simp only [Fin.val_zero, Int.ofNat_zero]
  rw [hf0, hsum_nz, f11_S_div11]
  ring

theorem U11_f11_eq (z : ℍ) : U11_f11 z = f11 z := by
  let h : ℂ → ℂ := fun w => (U11_f11C w - f11C w) / f11C w
  have hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im} :=
    (U11_f11C_differentiableOn.sub f11C_differentiableOn).div f11C_differentiableOn
      fun w hw => f11C_ne_zero hw
  have hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (w : ℍ),
      h (((γ : SL(2, ℤ)) • w : ℍ) : ℂ) = h (w : ℂ) := by
    intro γ w
    dsimp [h]
    rw [U11_f11C_eq, U11_f11C_eq, f11C_eq, f11C_eq]
    erw [U11_f11_Gamma0 γ w, f11_Gamma0 γ w]
    have hden_ne : slDenom (γ : SL(2, ℤ)) w ≠ 0 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) w
    have hf_ne : f11 w ≠ 0 := f11_ne_zero w
    field_simp [hden_ne, hf_ne] <;> ring
  let d : ℕ → ℂ := fun n => (c11 (11 * n) : ℂ) - (c11 n : ℂ)
  have hd0 : d 0 = 0 := by simp [d, c11_zero]
  have hd1 : d 1 = 0 := by simp [d, c11_one, c11_eleven]
  obtain ⟨B, hB_pos, hB⟩ := c11_exp_bound
  have hbd : ∀ n : ℕ, ‖d n‖ ≤ (2 * B) * ((2 ^ 11 : ℝ)) ^ n := by
    intro n
    dsimp [d]
    have h1 : ‖(c11 (11 * n) : ℂ)‖ ≤ B * (2 ^ 11 : ℝ) ^ n := by
      simpa [pow_mul] using hB (11 * n)
    have h2 : ‖(c11 n : ℂ)‖ ≤ B * (2 ^ 11 : ℝ) ^ n := by
      have hpow : (2 : ℝ) ^ n ≤ (2 ^ 11 : ℝ) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (hB n).trans (mul_le_mul_of_nonneg_left hpow hB_pos.le)
    calc ‖(c11 (11 * n) : ℂ) - (c11 n : ℂ)‖
        ≤ ‖(c11 (11 * n) : ℂ)‖ + ‖(c11 n : ℂ)‖ := norm_sub_le _ _
      _ ≤ B * (2 ^ 11 : ℝ) ^ n + B * (2 ^ 11 : ℝ) ^ n := add_le_add h1 h2
      _ = (2 * B) * (2 ^ 11 : ℝ) ^ n := by ring
  obtain ⟨Y₁, C₁, hY₁_pos, hC₁_pos, hTail⟩ :=
    series_tail_sq_bound d hd0 hd1 (by positivity) (by positivity) hbd
  obtain ⟨Y₀, hY₀_pos, hLow⟩ := f11C_norm_ge_half_qOf
  have hdiff_has : ∀ w : ℍ,
      HasSum (fun n : ℕ => d n * (qOf (w : ℂ)) ^ n) (U11_f11 w - f11 w) := by
    intro w
    have h1 := hecke_div_hasSum 11 w
    have h2 := f11_hasSum w
    have h2' : HasSum (fun n : ℕ => (c11 n : ℂ) * (qOf (w : ℂ)) ^ n) (f11 w) :=
      h2.congr_fun fun n => by unfold Function.Periodic.qParam qOf; simp
    simpa [d, sub_mul] using h1.sub h2'
  have hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h (w : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 4 * C₁
    have hK_pos : 0 < K := by positivity
    let Y : ℝ := max Y₀ (max Y₁ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨Y, fun w hw => ?_⟩
    have hw0 : Y₀ ≤ w.im := le_trans (le_max_left _ _) hw
    have hw1 : Y₁ ≤ w.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw_exp : -Real.log (ε / K) / (2 * Real.pi) < w.im := by
      have h1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)
      linarith
    have hnum := hTail w hw1 (U11_f11 w - f11 w) (hdiff_has w)
    have hden := hLow w hw0
    have hq_pos : 0 < ‖qOf (w : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (w : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK_pos)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hw_exp
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    dsimp [h]
    rw [U11_f11C_eq, f11C_eq, norm_div]
    rw [f11C_eq] at hden
    calc ‖U11_f11 w - f11 w‖ / ‖f11 w‖
        ≤ (C₁ * ‖qOf (w : ℂ)‖ ^ 2) / ((1 / 2 : ℝ) * ‖qOf (w : ℂ)‖) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * C₁ * ‖qOf (w : ℂ)‖ := by field_simp [hq_pos.ne']
      _ < 2 * C₁ * (ε / K) := mul_lt_mul_of_pos_left hq_lt (by positivity)
      _ = ε / 2 := by dsimp [K]; field_simp [hC₁_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h ((ModularGroup.S • w : ℍ) : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 22 * C₁
    have hK_pos : 0 < K := by positivity
    let Y : ℝ := max (11 * Y₀) (max Y₁ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨Y, fun w hw => ?_⟩
    have hw0 : 11 * Y₀ ≤ w.im := le_trans (le_max_left _ _) hw
    have hw1 : Y₁ ≤ w.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw_exp : -Real.log (ε / K) / (2 * Real.pi) < w.im := by
      have h1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)
      linarith
    let w11 : ℍ := heckeDivPt 11 0 w
    have hw11_im : w11.im = w.im / 11 := by
      change (((w : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)).im = w.im / 11
      rw [Int.cast_zero, add_zero, Nat.cast_ofNat, div_eq_mul_inv,
        ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      change w.im * 11⁻¹ = w.im / 11
      ring
    have hw11_Y0 : Y₀ ≤ w11.im := by rw [hw11_im]; linarith
    have hnum := hTail w hw1 (U11_f11 w - f11 w) (hdiff_has w)
    have hden := hLow w11 hw11_Y0
    have hw_ne : (w : ℂ) ≠ 0 := fun h0 => w.im_pos.ne' (by simpa using congrArg Complex.im h0)
    have hf11_ne : f11 w11 ≠ 0 := f11_ne_zero w11
    have hS_eq : h ((ModularGroup.S • w : ℍ) : ℂ) =
        -11 * ((U11_f11 w - f11 w) / f11 w11) := by
      dsimp [h]
      rw [U11_f11C_eq, f11C_eq]
      erw [U11_f11_S w, f11_S_div11 w]
      change ((w : ℂ) ^ 2 * (U11_f11 w - f11 w)) / (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 w11) = _
      field_simp [hw_ne, hf11_ne] <;> ring
    rw [hS_eq, norm_mul, norm_neg, show ‖(11 : ℂ)‖ = (11 : ℝ) by norm_num, norm_div]
    rw [f11C_eq] at hden
    have hq_sq_le : ‖qOf (w : ℂ)‖ ^ 2 ≤ ‖qOf (w : ℂ)‖ * ‖qOf (w11 : ℂ)‖ := by
      have hle_w11 : ‖qOf (w : ℂ)‖ ≤ ‖qOf (w11 : ℂ)‖ := by
        rw [qOf_norm, qOf_norm, Real.exp_le_exp]
        have him1 : (w : ℂ).im = w.im := rfl
        have him2 : (w11 : ℂ).im = w11.im := rfl
        rw [him1, him2, hw11_im]
        nlinarith [Real.pi_pos, w.im_pos]
      rw [sq]
      exact mul_le_mul_of_nonneg_left hle_w11 (norm_nonneg _)
    have hq11_pos : 0 < ‖qOf (w11 : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (w : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK_pos)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hw_exp
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    calc (11 : ℝ) * (‖U11_f11 w - f11 w‖ / ‖f11 w11‖)
        ≤ 11 * ((C₁ * ‖qOf (w : ℂ)‖ ^ 2) / ((1 / 2 : ℝ) * ‖qOf (w11 : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hden) (by norm_num)
      _ ≤ 11 * ((C₁ * (‖qOf (w : ℂ)‖ * ‖qOf (w11 : ℂ)‖)) / ((1 / 2 : ℝ) * ‖qOf (w11 : ℂ)‖)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_sq_le hC₁_pos.le) (by positivity))
            (by norm_num)
      _ = K * ‖qOf (w : ℂ)‖ := by
          dsimp [K]; field_simp [hq11_pos.ne']; ring
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hq_lt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hzero_all := gamma0_11_cusp_vanishing_zero h hd hinv hinf hzero z
  dsimp [h] at hzero_all
  rw [U11_f11C_eq, f11C_eq] at hzero_all
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hzero_all).resolve_right (f11_ne_zero z))

theorem c11_eleven_mul (n : ℕ) : c11 (11 * n) = c11 n := by
  let d : ℕ → ℂ := fun k => (c11 (11 * k) : ℂ) - (c11 k : ℂ)
  have hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun k : ℕ => d k * q ^ k) := by
    intro q hq
    have hq_norm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have hs1 : Summable (fun k : ℕ => (c11 (11 * k) : ℂ) * q ^ k) := by
      rcases eq_or_ne q 0 with rfl | hq0
      · exact (summable_nat_add_iff 1).mp (by simp [summable_zero])
      · let r : ℂ := ((Real.exp (Real.log ‖q‖ / 11) : ℝ) : ℂ)
        have hr_ball : r ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
          have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq_norm
          linarith
        have hF := (F11_hasSum hr_ball).summable
        have hInj : Function.Injective (fun k : ℕ => 11 * k) :=
          fun a b hab => Nat.eq_of_mul_eq_mul_left (by norm_num) hab
        have hsub := (hF.comp_injective hInj).norm
        refine Summable.of_norm_bounded hsub ?_
        intro k
        dsimp only [Function.comp_def]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), pow_mul, ← Real.exp_nat_mul]
        have hre : ((11 : ℕ) : ℝ) * (Real.log ‖q‖ / 11) = Real.log ‖q‖ := by push_cast; ring
        rw [hre, Real.exp_log (norm_pos_iff.mpr hq0)]
    have hs2 : Summable (fun k : ℕ => (c11 k : ℂ) * q ^ k) := (F11_hasSum hq).summable
    exact (hs1.sub hs2).congr fun k => by dsimp [d]; ring
  have hzero : ∀ q ∈ Metric.ball (0 : ℂ) 1, ∑' k : ℕ, d k * q ^ k = 0 := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · have h0 : (fun k : ℕ => d k * (0 : ℂ) ^ k) = fun _ => 0 := by
        funext k
        cases k with
        | zero => simp [d, c11_zero]
        | succ k => simp
      rw [h0, tsum_zero]
    · have hq_norm : 0 < ‖q‖ ∧ ‖q‖ < 1 :=
        ⟨norm_pos_iff.mpr hq0, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩
      let y : ℝ := -Real.log ‖q‖ / (2 * Real.pi)
      have hy : 0 < y := by
        have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq_norm.1 hq_norm.2
        have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
        exact div_pos (by linarith) hpi
      let x : ℝ := Complex.arg q / (2 * Real.pi)
      let z : ℍ := ⟨(x : ℂ) + Complex.I * (y : ℂ), by
        change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im
        simp [Complex.add_im, Complex.mul_im]; exact hy⟩
      have hqz : qOf (z : ℂ) = q := by
        dsimp [qOf, z]
        have hArg : 2 * ↑Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)) =
            (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          dsimp [x, y]
          calc 2 * ↑Real.pi * Complex.I * ((↑(Complex.arg q / (2 * Real.pi)) : ℂ) +
                  Complex.I * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ))
              = 2 * ↑Real.pi * (Complex.I * Complex.I) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by ring
            _ = 2 * ↑Real.pi * (-1) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by rw [hI]
            _ = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
                  push_cast; field_simp [hpi]
        rw [hArg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq_norm.1]
        exact Complex.norm_mul_exp_arg_mul_I q
      rw [← hqz]
      have h1 := hecke_div_hasSum 11 z
      have h2 := f11_hasSum z
      have hSub := h1.summable.tsum_sub h2.summable
      rw [h1.tsum_eq, h2.tsum_eq] at hSub
      rw [Nat.cast_ofNat] at hSub
      have hqp : Function.Periodic.qParam 1 (z : ℂ) = qOf (z : ℂ) := by
        unfold Function.Periodic.qParam qOf; simp
      have hSub' : (∑' k : ℕ, d k * qOf (z : ℂ) ^ k) = U11_f11 z - f11 z := by
        unfold U11_f11
        rw [← hSub]
        refine tsum_congr fun k => ?_
        dsimp [d]
        rw [hqp]
        ring
      rw [hSub', U11_f11_eq z, sub_self]
  have hd_zero := eq_zero_of_tsum_ball_eq_zero d hsum hzero n
  dsimp [d] at hd_zero
  exact Int.cast_injective (sub_eq_zero.mp hd_zero)

theorem c11_eleven_pow (k : ℕ) (hk : 1 ≤ k) : c11 (11 ^ k) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simpa using c11_eleven
      | succ k' =>
          rw [pow_succ', c11_eleven_mul]
          exact ih (by omega)

/-! ### Part 4B: `T_p f₁₁ = c₁₁(p) f₁₁`, Prime-Power Recurrence, and Multiplicativity -/

noncomputable def Tp_f11 (p : ℕ) [NeZero p] (z : ℍ) : ℂ :=
  (p : ℂ) * f11 (heckeInfPt p z) +
    ((p : ℂ)⁻¹) * ∑ j : Fin p, f11 (heckeDivPt p (j : ℤ) z)

private noncomputable def Tp_f11C (p : ℕ) (z : ℂ) : ℂ :=
  (p : ℂ) * f11C ((p : ℂ) * z) +
    ((p : ℂ)⁻¹) * ∑ j : Fin p, f11C ((z + (j : ℂ)) / (p : ℂ))

private lemma Tp_f11C_eq (p : ℕ) [NeZero p] (z : ℍ) :
    Tp_f11C p (z : ℂ) = Tp_f11 p z := by
  dsimp [Tp_f11C, Tp_f11]
  congr 1
  · congr 1
    change f11C ((heckeInfPt p z : ℍ) : ℂ) = f11 (heckeInfPt p z)
    exact f11C_eq _
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change f11C ((heckeDivPt p (j : ℤ) z : ℍ) : ℂ) = f11 (heckeDivPt p (j : ℤ) z)
    exact f11C_eq _

private lemma Tp_f11C_differentiableOn (p : ℕ) [NeZero p] :
    DifferentiableOn ℂ (Tp_f11C p) {z : ℂ | 0 < z.im} := by
  have hp : 0 < p := NeZero.pos p
  have h1 : DifferentiableOn ℂ (fun z : ℂ => (p : ℂ) * f11C ((p : ℂ) * z)) {z : ℂ | 0 < z.im} := by
    have hmul : Differentiable ℂ (fun z : ℂ => (p : ℂ) * z) := differentiable_id.const_mul _
    refine (f11C_differentiableOn.comp hmul.differentiableOn fun z hz => ?_).const_mul _
    change 0 < ((p : ℂ) * z).im
    rw [← Complex.ofReal_natCast p, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hp) hz
  have h2term : ∀ j : Fin p,
      DifferentiableOn ℂ (fun z : ℂ => f11C ((z + (j : ℂ)) / (p : ℂ))) {z : ℂ | 0 < z.im} := by
    intro j
    have hlin : Differentiable ℂ (fun z : ℂ => (z + (j : ℂ)) / (p : ℂ)) :=
      (differentiable_id.add_const _).div_const _
    refine f11C_differentiableOn.comp hlin.differentiableOn fun z hz => ?_
    change 0 < ((z + (j : ℂ)) / (p : ℂ)).im
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast p, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_pos hz (inv_pos.mpr (Nat.cast_pos.mpr hp))
  have h2sum_finset : ∀ s : Finset (Fin p),
      DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ s, f11C ((z + (j : ℂ)) / (p : ℂ))) {z : ℂ | 0 < z.im} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (differentiableOn_const (0 : ℂ))
    | @insert a s ha ih =>
        have hEq : (fun z : ℂ => ∑ j ∈ insert a s, f11C ((z + (j : ℂ)) / (p : ℂ))) =
            fun z : ℂ => f11C ((z + (a : ℂ)) / (p : ℂ)) +
              ∑ j ∈ s, f11C ((z + (j : ℂ)) / (p : ℂ)) := by
          funext z; exact Finset.sum_insert ha
        rw [hEq]
        exact (h2term a).add ih
  exact h1.add ((h2sum_finset Finset.univ).const_mul ((p : ℂ)⁻¹))

private def tpCoeff (p n : ℕ) : ℤ :=
  c11 (p * n) + if p ∣ n then (p : ℤ) * c11 (n / p) else 0

private lemma Tp_f11_hasSum (p : ℕ) [NeZero p] (z : ℍ) :
    HasSum (fun n : ℕ => (tpCoeff p n : ℂ) * (qOf (z : ℂ)) ^ n) (Tp_f11 p z) := by
  have h1 := hecke_inf_hasSum p z
  have h2 := hecke_div_hasSum p z
  have hadd := h1.add h2
  refine hadd.congr_fun fun n => ?_
  dsimp [tpCoeff, Tp_f11]
  split_ifs <;> push_cast <;> ring

private def heckeTerm (p : ℕ) [NeZero p] (z : ℍ) : Option (Fin p) → ℂ
  | none => (p : ℂ) * f11 (heckeInfPt p z)
  | some j => ((p : ℂ)⁻¹) * f11 (heckeDivPt p (j : ℤ) z)

private lemma Tp_f11_eq_sum (p : ℕ) [NeZero p] (z : ℍ) :
    Tp_f11 p z = ∑ x : Option (Fin p), heckeTerm p z x := by
  rw [Fintype.sum_option]
  dsimp [Tp_f11, heckeTerm]
  rw [Finset.mul_sum]

private lemma Tp_f11_Gamma0 (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11)
    (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    Tp_f11 p ((γ : SL(2, ℤ)) • z) =
      slDenom (γ : SL(2, ℤ)) z ^ 2 * Tp_f11 p z := by
  classical
  have hc0 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 11) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp γ.2
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hc0
  let a : ℤ := (γ : SL(2, ℤ)) 0 0
  let b : ℤ := (γ : SL(2, ℤ)) 0 1
  let d : ℤ := (γ : SL(2, ℤ)) 1 1
  have hdet : a * d - b * (11 * c') = 1 := by
    have h := (γ : SL(2, ℤ)).2
    rw [Matrix.det_fin_two] at h
    change a * d - b * ((γ : SL(2, ℤ)) 1 0) = 1 at h
    rw [hc'] at h
    exact h
  have hden_γ_ne : ((11 * c' : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    have h1 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) z
    rw [slDenom_eval_hecke] at h1
    change (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 at h1
    rwa [hc'] at h1
  have hden_γ_ne' : (11 : ℂ) * (c' : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    push_cast at hden_γ_ne; exact hden_γ_ne
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp11Z : ((11 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd 11 p).mp h0
    have hnat : p ∣ 11 := Int.ofNat_dvd_left.mp hdvd
    exact hp11 (((by norm_num : Nat.Prime 11).dvd_iff_eq hp.out.ne_one).mp hnat).symm
  let σ : Option (Fin p) → Option (Fin p) := fun x =>
    match x with
    | none =>
        if (p : ℤ) ∣ c' then none
        else
          let j'Z : ZMod p := (d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹
          some ⟨j'Z.val, ZMod.val_lt _⟩
    | some j =>
        if (p : ℤ) ∣ a + 11 * (j : ℤ) * c' then none
        else
          let j'Z : ZMod p :=
            ((b + (j : ℤ) * d : ℤ) : ZMod p) * ((a + 11 * (j : ℤ) * c' : ℤ) : ZMod p)⁻¹
          some ⟨j'Z.val, ZMod.val_lt _⟩
  have hσ_inj : Function.Injective σ := by
    intro x₁ x₂ hEq
    cases x₁ with
    | none =>
        cases x₂ with
        | none => rfl
        | some j₂ =>
            exfalso
            dsimp only [σ] at hEq
            by_cases hc'd : (p : ℤ) ∣ c'
            · rw [if_pos hc'd] at hEq
              by_cases hj2d : (p : ℤ) ∣ a + 11 * (j₂ : ℤ) * c'
              · have ha_mod : (p : ℤ) ∣ a := by
                  rcases hc'd with ⟨q, hq⟩
                  rcases hj2d with ⟨r, hr⟩
                  exact ⟨r - 11 * (j₂ : ℤ) * q, by rw [hq] at hr; linarith⟩
                have h1 := congrArg (Int.cast (R := ZMod p)) hdet
                have h0a : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha_mod
                have h0c : (c' : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c' p).mpr hc'd
                push_cast at h1; rw [h0a, h0c] at h1
                simp at h1
              · rw [if_neg hj2d] at hEq
                cases hEq
            · rw [if_neg hc'd] at hEq
              by_cases hj2d : (p : ℤ) ∣ a + 11 * (j₂ : ℤ) * c'
              · rw [if_pos hj2d] at hEq
                cases hEq
              · rw [if_neg hj2d] at hEq
                have hval : ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹).val =
                    (((b + (j₂ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹).val :=
                  congrArg Fin.val (Option.some.inj hEq)
                have hz_eq : ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹) =
                    (((b + (j₂ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹) := by
                  rw [← ZMod.natCast_zmod_val ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹),
                    ← ZMod.natCast_zmod_val (((b + (j₂ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹),
                    hval]
                have h11c_ne : ((11 * c' : ℤ) : ZMod p) ≠ 0 := by
                  intro h0
                  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (11 * c') p).mp h0
                  have hnat : p ∣ 11 * c'.natAbs := by
                    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hdvd
                  rcases hp.out.dvd_mul.mp hnat with hp11' | hpc'
                  · exact hp11 (((by norm_num : Nat.Prime 11).dvd_iff_eq hp.out.ne_one).mp hp11').symm
                  · exact hc'd (Int.ofNat_dvd_left.mpr hpc')
                have haj_ne : ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) ≠ 0 :=
                  fun h0 => hj2d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
                have hcross := congrArg (fun u : ZMod p =>
                  u * ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)) hz_eq
                dsimp only at hcross
                have hL : (d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹ *
                    ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) =
                    (d : ZMod p) * ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) := by
                  rw [mul_assoc (d : ZMod p), inv_mul_cancel₀ h11c_ne, mul_one]
                have hR : ((b + (j₂ : ℤ) * d : ℤ) : ZMod p) *
                    ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹ *
                    ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) =
                    ((b + (j₂ : ℤ) * d : ℤ) : ZMod p) * ((11 * c' : ℤ) : ZMod p) := by
                  calc _ = ((b + (j₂ : ℤ) * d : ℤ) : ZMod p) * ((11 * c' : ℤ) : ZMod p) *
                        (((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹ *
                          ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)) := by ring
                    _ = _ := by rw [inv_mul_cancel₀ haj_ne, mul_one]
                rw [hL, hR] at hcross
                have hdetZ := congrArg (Int.cast (R := ZMod p)) hdet
                push_cast at hdetZ hcross
                have h10 : (1 : ZMod p) = 0 := by linear_combination -hdetZ + hcross
                exact one_ne_zero h10
    | some j₁ =>
        cases x₂ with
        | none =>
            exfalso
            dsimp only [σ] at hEq
            by_cases hj1d : (p : ℤ) ∣ a + 11 * (j₁ : ℤ) * c'
            · rw [if_pos hj1d] at hEq
              by_cases hc'd : (p : ℤ) ∣ c'
              · have ha_mod : (p : ℤ) ∣ a := by
                  rcases hc'd with ⟨q, hq⟩
                  rcases hj1d with ⟨r, hr⟩
                  exact ⟨r - 11 * (j₁ : ℤ) * q, by rw [hq] at hr; linarith⟩
                have h1 := congrArg (Int.cast (R := ZMod p)) hdet
                have h0a : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha_mod
                have h0c : (c' : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c' p).mpr hc'd
                push_cast at h1; rw [h0a, h0c] at h1
                simp at h1
              · rw [if_neg hc'd] at hEq
                cases hEq
            · rw [if_neg hj1d] at hEq
              by_cases hc'd : (p : ℤ) ∣ c'
              · rw [if_pos hc'd] at hEq
                cases hEq
              · rw [if_neg hc'd] at hEq
                have hval : (((b + (j₁ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹).val =
                    ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹).val :=
                  congrArg Fin.val (Option.some.inj hEq)
                have hz_eq : (((b + (j₁ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹) =
                    ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹) := by
                  rw [← ZMod.natCast_zmod_val (((b + (j₁ : ℤ) * d : ℤ) : ZMod p) *
                      ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹),
                    ← ZMod.natCast_zmod_val ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹),
                    hval]
                have h11c_ne : ((11 * c' : ℤ) : ZMod p) ≠ 0 := by
                  intro h0
                  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (11 * c') p).mp h0
                  have hnat : p ∣ 11 * c'.natAbs := by
                    simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hdvd
                  rcases hp.out.dvd_mul.mp hnat with hp11' | hpc'
                  · exact hp11 (((by norm_num : Nat.Prime 11).dvd_iff_eq hp.out.ne_one).mp hp11').symm
                  · exact hc'd (Int.ofNat_dvd_left.mpr hpc')
                have haj_ne : ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) ≠ 0 :=
                  fun h0 => hj1d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
                have hcross := congrArg (fun u : ZMod p =>
                  u * ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)) hz_eq
                dsimp only at hcross
                have hL : ((b + (j₁ : ℤ) * d : ℤ) : ZMod p) *
                    ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹ *
                    ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) =
                    ((b + (j₁ : ℤ) * d : ℤ) : ZMod p) * ((11 * c' : ℤ) : ZMod p) := by
                  calc _ = ((b + (j₁ : ℤ) * d : ℤ) : ZMod p) * ((11 * c' : ℤ) : ZMod p) *
                        (((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹ *
                          ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)) := by ring
                    _ = _ := by rw [inv_mul_cancel₀ haj_ne, mul_one]
                have hR : (d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹ *
                    ((11 * c' : ℤ) : ZMod p) * ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) =
                    (d : ZMod p) * ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) := by
                  rw [mul_assoc (d : ZMod p), inv_mul_cancel₀ h11c_ne, mul_one]
                rw [hL, hR] at hcross
                have hdetZ := congrArg (Int.cast (R := ZMod p)) hdet
                push_cast at hdetZ hcross
                have h10 : (1 : ZMod p) = 0 := by linear_combination -hdetZ - hcross
                exact one_ne_zero h10
        | some j₂ =>
            dsimp only [σ] at hEq
            by_cases hj1d : (p : ℤ) ∣ a + 11 * (j₁ : ℤ) * c'
            · rw [if_pos hj1d] at hEq
              by_cases hj2d : (p : ℤ) ∣ a + 11 * (j₂ : ℤ) * c'
              · have hc'_ne : (c' : ZMod p) ≠ 0 := by
                  intro h0c
                  have ha0 : (a : ZMod p) = 0 := by
                    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hj1d
                    push_cast at h1; rw [h0c] at h1; simpa using h1
                  have h1 := congrArg (Int.cast (R := ZMod p)) hdet
                  push_cast at h1; rw [ha0, h0c] at h1; simp at h1
                have h1 : (a : ZMod p) + (11 : ZMod p) * ((j₁ : ℕ) : ZMod p) * (c' : ZMod p) = 0 := by
                  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hj1d
                  push_cast at h0; exact h0
                have h2 : (a : ZMod p) + (11 : ZMod p) * ((j₂ : ℕ) : ZMod p) * (c' : ZMod p) = 0 := by
                  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hj2d
                  push_cast at h0; exact h0
                have h3 : (11 : ZMod p) * (c' : ZMod p) *
                    (((j₁ : ℕ) : ZMod p) - ((j₂ : ℕ) : ZMod p)) = 0 := by
                  linear_combination h1 - h2
                have hjz : ((j₁ : ℕ) : ZMod p) = ((j₂ : ℕ) : ZMod p) :=
                  sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left
                    (mul_ne_zero (by simpa using hp11Z) hc'_ne))
                have hval := congrArg ZMod.val hjz
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hval
                exact congrArg some (Fin.ext hval)
              · rw [if_neg hj2d] at hEq
                cases hEq
            · rw [if_neg hj1d] at hEq
              by_cases hj2d : (p : ℤ) ∣ a + 11 * (j₂ : ℤ) * c'
              · rw [if_pos hj2d] at hEq
                cases hEq
              · rw [if_neg hj2d] at hEq
                let j'Z : ZMod p :=
                  ((b + (j₁ : ℤ) * d : ℤ) : ZMod p) * ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p)⁻¹
                let j''Z : ZMod p :=
                  ((b + (j₂ : ℤ) * d : ℤ) : ZMod p) * ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p)⁻¹
                have hval : j'Z.val = j''Z.val := congrArg Fin.val (Option.some.inj hEq)
                have hj'2 : j'Z = j''Z := by
                  rw [← ZMod.natCast_zmod_val j'Z, ← ZMod.natCast_zmod_val j''Z, hval]
                have haj1_ne : ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) ≠ 0 :=
                  fun h0 => hj1d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
                have haj2_ne : ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) ≠ 0 :=
                  fun h0 => hj2d ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
                have h1e : ((a : ZMod p) + 11 * ((j₁ : ℕ) : ZMod p) * (c' : ZMod p)) * j'Z =
                    (b : ZMod p) + ((j₁ : ℕ) : ZMod p) * (d : ZMod p) := by
                  have h1 : ((a + 11 * (j₁ : ℤ) * c' : ℤ) : ZMod p) * j'Z =
                      ((b + (j₁ : ℤ) * d : ℤ) : ZMod p) := by
                    dsimp [j'Z]; rw [mul_left_comm, mul_inv_cancel₀ haj1_ne, mul_one]
                  push_cast at h1; exact h1
                have h2e : ((a : ZMod p) + 11 * ((j₂ : ℕ) : ZMod p) * (c' : ZMod p)) * j'Z =
                    (b : ZMod p) + ((j₂ : ℕ) : ZMod p) * (d : ZMod p) := by
                  have h2 : ((a + 11 * (j₂ : ℤ) * c' : ℤ) : ZMod p) * j'Z =
                      ((b + (j₂ : ℤ) * d : ℤ) : ZMod p) := by
                    rw [hj'2]; dsimp [j''Z]; rw [mul_left_comm, mul_inv_cancel₀ haj2_ne, mul_one]
                  push_cast at h2; exact h2
                have hd_sub_ne : (d : ZMod p) - 11 * (c' : ZMod p) * j'Z ≠ 0 := by
                  intro h0
                  have hdetZ := congrArg (Int.cast (R := ZMod p)) hdet
                  push_cast at hdetZ
                  have h10 : (0 : ZMod p) = 1 := by
                    linear_combination
                      -((a : ZMod p) + 11 * ((j₁ : ℕ) : ZMod p) * (c' : ZMod p)) * h0 -
                      11 * (c' : ZMod p) * h1e + hdetZ
                  exact zero_ne_one h10
                have hdiff : (((j₁ : ℕ) : ZMod p) - ((j₂ : ℕ) : ZMod p)) *
                    ((d : ZMod p) - 11 * (c' : ZMod p) * j'Z) = 0 := by
                  linear_combination h2e - h1e
                have hjz : ((j₁ : ℕ) : ZMod p) = ((j₂ : ℕ) : ZMod p) :=
                  sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hd_sub_ne)
                have hval' := congrArg ZMod.val hjz
                rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hval'
                exact congrArg some (Fin.ext hval')
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hterm : ∀ x : Option (Fin p),
      heckeTerm p ((γ : SL(2, ℤ)) • z) x =
        slDenom (γ : SL(2, ℤ)) z ^ 2 * heckeTerm p z (σ x) := by
    intro x
    cases x with
    | none =>
        dsimp only [σ, heckeTerm]
        by_cases hc'd : (p : ℤ) ∣ c'
        · rw [if_pos hc'd]
          rcases hc'd with ⟨c'', hc''⟩
          let γ' : SL(2, ℤ) :=
            ⟨!![a, (p : ℤ) * b; 11 * c'', d], by
              rw [Matrix.det_fin_two]
              change a * d - ((p : ℤ) * b) * (11 * c'') = 1
              linear_combination hdet + 11 * b * hc''⟩
          have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 11 := by
            rw [CongruenceSubgroup.Gamma0_mem]
            change ((11 * c'' : ℤ) : ZMod 11) = 0
            push_cast; rw [show (11 : ZMod 11) = 0 from rfl, zero_mul]
          let w : ℍ := heckeInfPt p z
          have hden_eq : slDenom γ' w = slDenom (γ : SL(2, ℤ)) z := by
            rw [slDenom_eval_hecke, slDenom_eval_hecke]
            change ((11 * c'' : ℤ) : ℂ) * ((p : ℂ) * (z : ℂ)) + (d : ℂ) =
              (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
            rw [hc', hc'']; push_cast; ring
          have hpt : heckeInfPt p ((γ : SL(2, ℤ)) • z) = γ' • w := by
            apply UpperHalfPlane.ext
            rw [sl_smul_coe_hecke]
            dsimp only [heckeInfPt, w]
            rw [sl_smul_coe_hecke]
            change (p : ℂ) * (((a : ℂ) * (z : ℂ) + (b : ℂ)) /
                ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ))) =
              ((a : ℂ) * ((p : ℂ) * (z : ℂ)) + (((p : ℤ) * b : ℤ) : ℂ)) /
                (((11 * c'' : ℤ) : ℂ) * ((p : ℂ) * (z : ℂ)) + (d : ℂ))
            rw [hc', hc'']; push_cast
            have hden : 11 * (c'' : ℂ) * ((p : ℂ) * (z : ℂ)) + (d : ℂ) =
                11 * ((p : ℂ) * (c'' : ℂ)) * (z : ℂ) + (d : ℂ) := by ring
            rw [hden, ← mul_div_assoc]
            congr 1; ring
          dsimp only [heckeTerm]
          erw [hpt, f11_Gamma0 ⟨γ', hγ'_mem⟩ w, hden_eq]
          dsimp only [w]
          ring
        · rw [if_neg hc'd]
          let j'Z : ZMod p := (d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹
          let j' : Fin p := ⟨j'Z.val, ZMod.val_lt _⟩
          have h11c_ne : ((11 * c' : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (11 * c') p).mp h0
            have hnat : p ∣ 11 * c'.natAbs := by
              simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hdvd
            rcases hp.out.dvd_mul.mp hnat with hp11' | hpc'
            · exact hp11 (((by norm_num : Nat.Prime 11).dvd_iff_eq hp.out.ne_one).mp hp11').symm
            · exact hc'd (Int.ofNat_dvd_left.mpr hpc')
          have hj'_mod : (p : ℤ) ∣ d - 11 * c' * (j' : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hj'z : ((j' : ℤ) : ZMod p) = (d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹ := by
              have hv := ZMod.natCast_zmod_val ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹)
              change ((j' : ℕ) : ZMod p) = _ at hv
              rw [show ((j' : ℤ) : ZMod p) = ((j' : ℕ) : ZMod p) from Int.cast_natCast _]
              exact hv
            rw [Int.cast_sub, Int.cast_mul, hj'z]
            calc (d : ZMod p) - ((11 * c' : ℤ) : ZMod p) * ((d : ZMod p) * ((11 * c' : ℤ) : ZMod p)⁻¹)
                = (d : ZMod p) - (d : ZMod p) * (((11 * c' : ℤ) : ZMod p) *
                    ((11 * c' : ℤ) : ZMod p)⁻¹) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ h11c_ne, mul_one, sub_self]
          let m : ℤ := (d - 11 * c' * (j' : ℤ)) / p
          have hm : (p : ℤ) * m = d - 11 * c' * (j' : ℤ) := Int.mul_ediv_cancel' hj'_mod
          let γ' : SL(2, ℤ) :=
            ⟨!![(p : ℤ) * a, b - a * (j' : ℤ); 11 * c', m], by
              rw [Matrix.det_fin_two]
              change ((p : ℤ) * a) * m - (b - a * (j' : ℤ)) * (11 * c') = 1
              linear_combination hdet + a * hm⟩
          have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 11 := by
            rw [CongruenceSubgroup.Gamma0_mem]
            change ((11 * c' : ℤ) : ZMod 11) = 0
            push_cast; rw [show (11 : ZMod 11) = 0 from rfl, zero_mul]
          let w : ℍ := heckeDivPt p (j' : ℤ) z
          have hmC' : (p : ℂ) * (m : ℂ) = (d : ℂ) - 11 * (c' : ℂ) * ((j' : ℕ) : ℂ) := by
            have h1 : ((p * m : ℤ) : ℂ) = ((d - 11 * c' * (j' : ℤ) : ℤ) : ℂ) := congrArg Int.cast hm
            push_cast at h1; exact h1
          have hmC : (m : ℂ) = ((d : ℂ) - 11 * (c' : ℂ) * ((j' : ℤ) : ℂ)) / (p : ℂ) := by
            apply mul_left_cancel₀ hpC
            calc (p : ℂ) * (m : ℂ) = (d : ℂ) - 11 * (c' : ℂ) * ((j' : ℤ) : ℂ) := by
                    exact_mod_cast hm
              _ = (p : ℂ) * (((d : ℂ) - 11 * (c' : ℂ) * ((j' : ℤ) : ℂ)) / (p : ℂ)) := by
                    field_simp [hpC]
          have hden_eq : slDenom γ' w = slDenom (γ : SL(2, ℤ)) z / (p : ℂ) := by
            rw [slDenom_eval_hecke, slDenom_eval_hecke]
            change ((11 * c' : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) + (m : ℂ) =
              ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)) / (p : ℂ)
            rw [hc', hmC]
            push_cast
            field_simp [hpC] <;> ring
          have hpt : heckeInfPt p ((γ : SL(2, ℤ)) • z) = γ' • w := by
            apply UpperHalfPlane.ext
            rw [sl_smul_coe_hecke]
            dsimp only [heckeInfPt, heckeDivPt, w]
            rw [sl_smul_coe_hecke]
            change (p : ℂ) * (((a : ℂ) * (z : ℂ) + (b : ℂ)) /
                ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ))) =
              ((((p : ℤ) * a : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) +
                  ((b - a * (j' : ℤ) : ℤ) : ℂ)) /
                (((11 * c' : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) + (m : ℂ))
            rw [hc']; push_cast
            exact mobius_inf_ndvd (p : ℂ) (a : ℂ) (b : ℂ) (c' : ℂ) (d : ℂ) (z : ℂ)
              ((j' : ℕ) : ℂ) (m : ℂ) hpC hmC'
          have hscal : (p : ℂ) * ((slDenom (γ : SL(2, ℤ)) z / (p : ℂ)) ^ 2 * f11 w) =
              slDenom (γ : SL(2, ℤ)) z ^ 2 * ((p : ℂ)⁻¹ * f11 w) := by
            field_simp [hpC]
          erw [hpt, f11_Gamma0 ⟨γ', hγ'_mem⟩ w, hden_eq, hscal]
    | some j =>
        dsimp only [σ, heckeTerm]
        by_cases hjd : (p : ℤ) ∣ a + 11 * (j : ℤ) * c'
        · rw [if_pos hjd]
          let r : ℤ := (a + 11 * (j : ℤ) * c') / p
          have hr : (p : ℤ) * r = a + 11 * (j : ℤ) * c' := Int.mul_ediv_cancel' hjd
          let γ' : SL(2, ℤ) :=
            ⟨!![r, b + (j : ℤ) * d; 11 * c', (p : ℤ) * d], by
              rw [Matrix.det_fin_two]
              change r * ((p : ℤ) * d) - (b + (j : ℤ) * d) * (11 * c') = 1
              linear_combination hdet + d * hr⟩
          have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 11 := by
            rw [CongruenceSubgroup.Gamma0_mem]
            change ((11 * c' : ℤ) : ZMod 11) = 0
            push_cast; rw [show (11 : ZMod 11) = 0 from rfl, zero_mul]
          let w : ℍ := heckeInfPt p z
          have hrC' : (p : ℂ) * (r : ℂ) = (a : ℂ) + 11 * ((j : ℕ) : ℂ) * (c' : ℂ) := by
            have h1 : ((p * r : ℤ) : ℂ) = ((a + 11 * (j : ℤ) * c' : ℤ) : ℂ) := congrArg Int.cast hr
            push_cast at h1; exact h1
          have hden_eq : slDenom γ' w = (p : ℂ) * slDenom (γ : SL(2, ℤ)) z := by
            rw [slDenom_eval_hecke, slDenom_eval_hecke]
            change ((11 * c' : ℤ) : ℂ) * ((p : ℂ) * (z : ℂ)) + (((p : ℤ) * d : ℤ) : ℂ) =
              (p : ℂ) * ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ))
            rw [hc']; push_cast; ring
          have hpt : heckeDivPt p (j : ℤ) ((γ : SL(2, ℤ)) • z) = γ' • w := by
            apply UpperHalfPlane.ext
            rw [sl_smul_coe_hecke]
            dsimp only [heckeDivPt, heckeInfPt, w]
            rw [sl_smul_coe_hecke]
            change (((a : ℂ) * (z : ℂ) + (b : ℂ)) /
                ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)) + ((j : ℤ) : ℂ)) / (p : ℂ) =
              ((r : ℂ) * ((p : ℂ) * (z : ℂ)) + ((b + (j : ℤ) * d : ℤ) : ℂ)) /
                (((11 * c' : ℤ) : ℂ) * ((p : ℂ) * (z : ℂ)) + (((p : ℤ) * d : ℤ) : ℂ))
            rw [hc']; push_cast
            exact mobius_div_dvd (p : ℂ) (a : ℂ) (b : ℂ) (c' : ℂ) (d : ℂ) (z : ℂ)
              ((j : ℕ) : ℂ) (r : ℂ) hpC hden_γ_ne' hrC'
          have hscal : (p : ℂ)⁻¹ * (((p : ℂ) * slDenom (γ : SL(2, ℤ)) z) ^ 2 * f11 w) =
              slDenom (γ : SL(2, ℤ)) z ^ 2 * ((p : ℂ) * f11 w) := by
            field_simp [hpC]
          erw [hpt, f11_Gamma0 ⟨γ', hγ'_mem⟩ w, hden_eq, hscal]
        · rw [if_neg hjd]
          let j'Z : ZMod p :=
            ((b + (j : ℤ) * d : ℤ) : ZMod p) * ((a + 11 * (j : ℤ) * c' : ℤ) : ZMod p)⁻¹
          let j' : Fin p := ⟨j'Z.val, ZMod.val_lt _⟩
          have haj_ne : ((a + 11 * (j : ℤ) * c' : ℤ) : ZMod p) ≠ 0 :=
            fun h0 => hjd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
          have hj'_mod : (p : ℤ) ∣ b + (j : ℤ) * d - (a + 11 * (j : ℤ) * c') * (j' : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hj'z : ((j' : ℤ) : ZMod p) = j'Z := by
              have hv := ZMod.natCast_zmod_val j'Z
              change ((j' : ℕ) : ZMod p) = j'Z at hv
              rw [show ((j' : ℤ) : ZMod p) = ((j' : ℕ) : ZMod p) from Int.cast_natCast _]
              exact hv
            rw [Int.cast_sub, Int.cast_mul, hj'z]
            dsimp only [j'Z]
            rw [mul_left_comm, mul_inv_cancel₀ haj_ne, mul_one, sub_self]
          let s : ℤ := (b + (j : ℤ) * d - (a + 11 * (j : ℤ) * c') * (j' : ℤ)) / p
          have hs : (p : ℤ) * s = b + (j : ℤ) * d - (a + 11 * (j : ℤ) * c') * (j' : ℤ) :=
            Int.mul_ediv_cancel' hj'_mod
          let γ' : SL(2, ℤ) :=
            ⟨!![a + 11 * (j : ℤ) * c', s; 11 * (p : ℤ) * c', d - 11 * c' * (j' : ℤ)], by
              rw [Matrix.det_fin_two]
              change (a + 11 * (j : ℤ) * c') * (d - 11 * c' * (j' : ℤ)) - s * (11 * (p : ℤ) * c') = 1
              linear_combination hdet - 11 * c' * hs⟩
          have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 11 := by
            rw [CongruenceSubgroup.Gamma0_mem]
            change ((11 * (p : ℤ) * c' : ℤ) : ZMod 11) = 0
            push_cast; rw [show (11 : ZMod 11) = 0 from rfl, zero_mul, zero_mul]
          let w : ℍ := heckeDivPt p (j' : ℤ) z
          have hsC' : (p : ℂ) * (s : ℂ) =
              (b : ℂ) + ((j : ℕ) : ℂ) * (d : ℂ) -
                ((a : ℂ) + 11 * ((j : ℕ) : ℂ) * (c' : ℂ)) * ((j' : ℕ) : ℂ) := by
            have h1 : ((p * s : ℤ) : ℂ) =
                ((b + (j : ℤ) * d - (a + 11 * (j : ℤ) * c') * (j' : ℤ) : ℤ) : ℂ) :=
              congrArg Int.cast hs
            push_cast at h1; exact h1
          have hden_eq : slDenom γ' w = slDenom (γ : SL(2, ℤ)) z := by
            rw [slDenom_eval_hecke, slDenom_eval_hecke]
            change ((11 * (p : ℤ) * c' : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) +
                ((d - 11 * c' * (j' : ℤ) : ℤ) : ℂ) =
              (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
            rw [hc']; push_cast; field_simp [hpC] <;> ring
          have hpt : heckeDivPt p (j : ℤ) ((γ : SL(2, ℤ)) • z) = γ' • w := by
            apply UpperHalfPlane.ext
            rw [sl_smul_coe_hecke]
            dsimp only [heckeDivPt, w]
            rw [sl_smul_coe_hecke]
            change (((a : ℂ) * (z : ℂ) + (b : ℂ)) /
                ((((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)) + ((j : ℤ) : ℂ)) / (p : ℂ) =
              (((a + 11 * (j : ℤ) * c' : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) + (s : ℂ)) /
                (((11 * (p : ℤ) * c' : ℤ) : ℂ) * (((z : ℂ) + ((j' : ℤ) : ℂ)) / (p : ℂ)) +
                  ((d - 11 * c' * (j' : ℤ) : ℤ) : ℂ))
            rw [hc']; push_cast
            exact mobius_div_p (p : ℂ) (a : ℂ) (b : ℂ) (c' : ℂ) (d : ℂ) (z : ℂ)
              ((j : ℕ) : ℂ) ((j' : ℕ) : ℂ) (s : ℂ) hpC hden_γ_ne' hsC'
          erw [hpt, f11_Gamma0 ⟨γ', hγ'_mem⟩ w, hden_eq]
          dsimp only [w, j', j'Z]
          ring
  have hsum_eq :
      (∑ x : Option (Fin p), heckeTerm p ((γ : SL(2, ℤ)) • z) x) =
        ∑ x : Option (Fin p), slDenom (γ : SL(2, ℤ)) z ^ 2 * heckeTerm p z (σ x) :=
    Finset.sum_congr rfl fun x _ => hterm x
  rw [Tp_f11_eq_sum, Tp_f11_eq_sum, hsum_eq, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv e (fun x => heckeTerm p z (e x)) (heckeTerm p z) (fun _ => rfl)

private lemma Tp_f11_S (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) (z : ℍ) :
    Tp_f11 p (ModularGroup.S • z) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
        Tp_f11 p (heckeDivPt 11 0 z) := by
  have hz_ne : (z : ℂ) ≠ 0 := fun h => z.im_pos.ne' (by simpa using congrArg Complex.im h)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let z11 : ℍ := heckeDivPt 11 0 z
  have hInf_S : heckeInfPt p (ModularGroup.S • z) =
      ModularGroup.S • heckeDivPt p 0 z := by
    apply UpperHalfPlane.ext
    rw [S_smul_coe_hecke]
    dsimp only [heckeInfPt, heckeDivPt]
    rw [S_smul_coe_hecke]
    change (p : ℂ) * (-(z : ℂ)⁻¹) = -(((z : ℂ) + ((0 : ℤ) : ℂ)) / (p : ℂ))⁻¹
    simp only [Int.cast_zero, add_zero]
    field_simp [hz_ne, hpC] <;> ring
  have hDiv0_S : heckeDivPt p 0 (ModularGroup.S • z) =
      ModularGroup.S • heckeInfPt p z := by
    apply UpperHalfPlane.ext
    rw [S_smul_coe_hecke]
    dsimp only [heckeDivPt, heckeInfPt]
    rw [S_smul_coe_hecke]
    change (-(z : ℂ)⁻¹ + ((0 : ℤ) : ℂ)) / (p : ℂ) = -((p : ℂ) * (z : ℂ))⁻¹
    simp only [Int.cast_zero, add_zero]
    field_simp [hz_ne, hpC] <;> ring
  have hdiv_comm : heckeDivPt 11 0 (heckeDivPt p 0 z) =
      heckeDivPt p 0 z11 := by
    apply UpperHalfPlane.ext
    change ((((z : ℂ) + ((0 : ℤ) : ℂ)) / (p : ℂ)) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ) =
      ((((z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)) + ((0 : ℤ) : ℂ)) / (p : ℂ)
    simp only [Int.cast_zero, add_zero]
    ring
  have hdiv_inf : heckeDivPt 11 0 (heckeInfPt p z) =
      heckeInfPt p z11 := by
    apply UpperHalfPlane.ext
    change ((p : ℂ) * (z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ) =
      (p : ℂ) * (((z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ))
    simp only [Int.cast_zero, add_zero]
    ring
  have hf_inf : (p : ℂ) * f11 (heckeInfPt p (ModularGroup.S • z)) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * ((p : ℂ)⁻¹ * f11 (heckeDivPt p 0 z11)) := by
    rw [hInf_S, f11_S_div11, hdiv_comm]
    change (p : ℂ) * (-(1 / 11 : ℂ) * (((z : ℂ) + ((0 : ℤ) : ℂ)) / (p : ℂ)) ^ 2 *
        f11 (heckeDivPt p 0 z11)) = _
    simp only [Int.cast_zero, add_zero]
    field_simp [hpC]
  have hf_div0 : (p : ℂ)⁻¹ * f11 (heckeDivPt p 0 (ModularGroup.S • z)) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * ((p : ℂ) * f11 (heckeInfPt p z11)) := by
    rw [hDiv0_S, f11_S_div11, hdiv_inf]
    change (p : ℂ)⁻¹ * (-(1 / 11 : ℂ) * ((p : ℂ) * (z : ℂ)) ^ 2 *
        f11 (heckeInfPt p z11)) = _
    field_simp [hpC]
  have hp11Z : ((11 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd 11 p).mp h0
    have hnat : p ∣ 11 := Int.ofNat_dvd_left.mp hdvd
    exact hp11 (((by norm_num : Nat.Prime 11).dvd_iff_eq hp.out.ne_one).mp hnat).symm
  have hp11Z' : (11 : ZMod p) ≠ 0 := by simpa using hp11Z
  let p1 : ℕ := p - 1
  have hp1_eq : p = p1 + 1 := (Nat.sub_add_cancel hp.out.pos).symm
  have hj_ne0 : ∀ j : Fin p1, ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := fun j h0' => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((j.1 + 1 : ℕ) : ℤ) p).mp (by simpa using h0')
    have hnat := Int.ofNat_dvd_left.mp this
    have hj_lt : j.1 + 1 < p := by omega
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hnat
    omega
  have hm0_aux : ∀ j : Fin p1,
      0 < (-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹).val := fun j => by
    have hm0 : -((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hp11Z' (hj_ne0 j)))
    exact Nat.pos_of_ne_zero fun hv => hm0 (by
      have := ZMod.natCast_zmod_val (-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹)
      rw [hv, Nat.cast_zero] at this
      exact this.symm)
  let σnz : Fin p1 → Fin p1 := fun j =>
    ⟨(-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹).val - 1, by
      have hpos := hm0_aux j
      have hlt : (-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹).val < p := ZMod.val_lt _
      omega⟩
  have hσnz_inj : Function.Injective σnz := by
    intro j₁ j₂ hj
    have hval1 : (σnz j₁).1 + 1 =
        (-((11 : ZMod p) * ((j₁.1 + 1 : ℕ) : ZMod p))⁻¹).val := by
      dsimp [σnz]; have := hm0_aux j₁; omega
    have hval2 : (σnz j₂).1 + 1 =
        (-((11 : ZMod p) * ((j₂.1 + 1 : ℕ) : ZMod p))⁻¹).val := by
      dsimp [σnz]; have := hm0_aux j₂; omega
    have hveq : (-((11 : ZMod p) * ((j₁.1 + 1 : ℕ) : ZMod p))⁻¹).val =
        (-((11 : ZMod p) * ((j₂.1 + 1 : ℕ) : ZMod p))⁻¹).val := by
      rw [← hval1, ← hval2, congrArg Fin.val hj]
    have hzeq : -((11 : ZMod p) * ((j₁.1 + 1 : ℕ) : ZMod p))⁻¹ =
        -((11 : ZMod p) * ((j₂.1 + 1 : ℕ) : ZMod p))⁻¹ := by
      have h1 := ZMod.natCast_zmod_val (-((11 : ZMod p) * ((j₁.1 + 1 : ℕ) : ZMod p))⁻¹)
      have h2 := ZMod.natCast_zmod_val (-((11 : ZMod p) * ((j₂.1 + 1 : ℕ) : ZMod p))⁻¹)
      rw [← h1, ← h2, hveq]
    have hmulz : (11 : ZMod p) * ((j₁.1 + 1 : ℕ) : ZMod p) =
        (11 : ZMod p) * ((j₂.1 + 1 : ℕ) : ZMod p) :=
      inv_injective (neg_injective hzeq)
    have hjz : ((j₁.1 + 1 : ℕ) : ZMod p) = ((j₂.1 + 1 : ℕ) : ZMod p) :=
      mul_left_cancel₀ hp11Z' hmulz
    have hvalj := congrArg ZMod.val hjz
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvalj
    exact Fin.ext (by omega)
  let enz := Equiv.ofBijective σnz (Finite.injective_iff_bijective.mp hσnz_inj)
  have hnz : ∀ j : Fin p1,
      (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z)) =
        -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
          ((p : ℂ)⁻¹ * f11 (heckeDivPt p (((σnz j).1 + 1 : ℕ) : ℤ) z11)) := by
    intro j
    let m : ℤ := ((σnz j).1 + 1 : ℕ)
    let jj : ℤ := (j.1 + 1 : ℕ)
    let j' : ℤ := 11 * m
    have hj'_mod : (p : ℤ) ∣ jj * j' + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hm_z : (m : ZMod p) = -((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹ := by
        have hpos := hm0_aux j
        have hval : (m : ℤ) = (-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹).val := by
          dsimp [m, σnz]; omega
        push_cast; rw [hval]
        exact_mod_cast ZMod.natCast_zmod_val (-((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹)
      have hj_ne : (11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 :=
        mul_ne_zero hp11Z' (hj_ne0 j)
      dsimp [j']
      push_cast
      rw [hm_z, show (jj : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) from Int.cast_natCast _]
      calc ((j.1 + 1 : ℕ) : ZMod p) * (11 * -((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹) + 1
          = -((11 * ((j.1 + 1 : ℕ) : ZMod p)) * ((11 : ZMod p) * ((j.1 + 1 : ℕ) : ZMod p))⁻¹) + 1 := by ring
        _ = -1 + 1 := by rw [mul_inv_cancel₀ hj_ne]
        _ = 0 := by ring
    let r : ℤ := (jj * j' + 1) / p
    have hr : (p : ℤ) * r = jj * j' + 1 := Int.mul_ediv_cancel' hj'_mod
    let γ : SL(2, ℤ) :=
      ⟨!![r, jj; j', p], by
        rw [Matrix.det_fin_two]
        change r * (p : ℤ) - jj * j' = 1
        linarith [hr]⟩
    have hγ_mem : γ ∈ CongruenceSubgroup.Gamma0 11 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      change ((11 * m : ℤ) : ZMod 11) = 0
      push_cast; rw [show (11 : ZMod 11) = 0 from rfl, zero_mul]
    let u : ℍ := heckeDivPt p j' z
    let w : ℍ := ModularGroup.S • u
    have hu_ne : (((z : ℂ) + (j' : ℂ)) / (p : ℂ)) ≠ 0 := by
      intro h0
      apply u.im_pos.ne'
      change (((z : ℂ) + (j' : ℂ)) / (p : ℂ)).im = 0
      rw [h0, Complex.zero_im]
    have hz'_ne : (z : ℂ) + (j' : ℂ) ≠ 0 := by
      intro h0; apply z.im_pos.ne'; have := congrArg Complex.im h0; simpa using this
    have hden_eq : slDenom γ w = (p : ℂ) * (z : ℂ) / ((z : ℂ) + (j' : ℂ)) := by
      rw [slDenom_eval_hecke, show w = ModularGroup.S • u from rfl, S_smul_coe_hecke]
      change (j' : ℂ) * -(((z : ℂ) + (j' : ℂ)) / (p : ℂ))⁻¹ + (p : ℂ) = _
      field_simp [hu_ne, hz'_ne, hpC] <;> ring
    have hrC : (r : ℂ) = ((jj : ℂ) * (j' : ℂ) + 1) / (p : ℂ) := by
      apply mul_left_cancel₀ hpC
      calc (p : ℂ) * (r : ℂ) = (jj : ℂ) * (j' : ℂ) + 1 := by exact_mod_cast hr
        _ = (p : ℂ) * (((jj : ℂ) * (j' : ℂ) + 1) / (p : ℂ)) := by field_simp [hpC]
    have hpt : heckeDivPt p jj (ModularGroup.S • z) = γ • w := by
      apply UpperHalfPlane.ext
      rw [sl_smul_coe_hecke]
      dsimp only [heckeDivPt, w, u]
      rw [S_smul_coe_hecke, S_smul_coe_hecke]
      change (-(z : ℂ)⁻¹ + (jj : ℂ)) / (p : ℂ) =
        ((r : ℂ) * -(((z : ℂ) + (j' : ℂ)) / (p : ℂ))⁻¹ + (jj : ℂ)) /
        ((j' : ℂ) * -(((z : ℂ) + (j' : ℂ)) / (p : ℂ))⁻¹ + (p : ℂ))
      have hden_rhs : ((j' : ℂ) * -(((z : ℂ) + (j' : ℂ)) / (p : ℂ))⁻¹ + (p : ℂ)) =
          (p : ℂ) * (z : ℂ) / ((z : ℂ) + (j' : ℂ)) := by
        field_simp [hu_ne, hz'_ne, hpC] <;> ring
      rw [hden_rhs, hrC]
      field_simp [hz_ne, hz'_ne, hpC] <;> ring
    have hu_div11 : heckeDivPt 11 0 u = heckeDivPt p m z11 := by
      apply UpperHalfPlane.ext
      change ((((z : ℂ) + ((11 * m : ℤ) : ℂ)) / (p : ℂ)) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ) =
        ((((z : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)) + (m : ℂ)) / (p : ℂ)
      simp only [Int.cast_zero, add_zero]
      push_cast; field_simp [hpC] <;> ring
    rw [hpt, f11_Gamma0 ⟨γ, hγ_mem⟩ w, hden_eq, show w = ModularGroup.S • u from rfl,
      f11_S_div11 u, hu_div11]
    change (p : ℂ)⁻¹ * (((p : ℂ) * (z : ℂ) / ((z : ℂ) + (j' : ℂ))) ^ 2 *
        (-(1 / 11 : ℂ) * (((z : ℂ) + (j' : ℂ)) / (p : ℂ)) ^ 2 * f11 (heckeDivPt p m z11))) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * ((p : ℂ)⁻¹ * f11 (heckeDivPt p m z11))
    field_simp [hpC, hz'_ne]
  have hsum_split : ∀ g : Fin p → ℂ,
      ∑ j : Fin p, g j = g ⟨0, hp.out.pos⟩ + ∑ j : Fin p1, g ⟨j.1 + 1, by omega⟩ := fun g =>
    (Fintype.sum_equiv (finCongr hp1_eq) g (fun k => g ⟨k.1, by omega⟩) (fun _ => rfl)).trans
      (Fin.sum_univ_succ _)
  have hperm :
      (∑ j : Fin p1, (p : ℂ)⁻¹ * f11 (heckeDivPt p (((σnz j).1 + 1 : ℕ) : ℤ) z11)) =
        ∑ j : Fin p1, (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) z11) :=
    Fintype.sum_equiv enz
      (fun j => (p : ℂ)⁻¹ * f11 (heckeDivPt p (((enz j).1 + 1 : ℕ) : ℤ) z11))
      (fun j => (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) z11)) (fun _ => rfl)
  have hsum_nz :
      (∑ j : Fin p1, (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z))) =
        -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
          ∑ j : Fin p1, (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) z11) := by
    have h1 :
        (∑ j : Fin p1, (p : ℂ)⁻¹ * f11 (heckeDivPt p ((j.1 + 1 : ℕ) : ℤ) (ModularGroup.S • z))) =
          ∑ j : Fin p1, -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
            ((p : ℂ)⁻¹ * f11 (heckeDivPt p (((σnz j).1 + 1 : ℕ) : ℤ) z11)) :=
      Finset.sum_congr rfl fun j _ => hnz j
    rw [h1, ← Finset.mul_sum, hperm]
  have hS1 := hsum_split (fun j => (p : ℂ)⁻¹ * f11 (heckeDivPt p (j : ℤ) (ModularGroup.S • z)))
  have hS2 := hsum_split (fun j => (p : ℂ)⁻¹ * f11 (heckeDivPt p (j : ℤ) z11))
  unfold Tp_f11
  rw [Finset.mul_sum, Finset.mul_sum, hS1, hS2]
  simp only [Fin.val_zero, Int.ofNat_zero]
  rw [hf_inf, hf_div0, hsum_nz]
  ring

theorem Tp_f11_eq (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) (z : ℍ) :
    Tp_f11 p z = (c11 p : ℂ) * f11 z := by
  let h : ℂ → ℂ := fun w => (Tp_f11C p w - (c11 p : ℂ) * f11C w) / f11C w
  have hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im} :=
    ((Tp_f11C_differentiableOn p).sub (f11C_differentiableOn.const_mul _)).div
      f11C_differentiableOn fun w hw => f11C_ne_zero hw
  have hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (w : ℍ),
      h (((γ : SL(2, ℤ)) • w : ℍ) : ℂ) = h (w : ℂ) := by
    intro γ w
    dsimp [h]
    rw [Tp_f11C_eq p, Tp_f11C_eq p, f11C_eq, f11C_eq]
    erw [Tp_f11_Gamma0 p hp11 γ w, f11_Gamma0 γ w]
    have hden_ne : slDenom (γ : SL(2, ℤ)) w ≠ 0 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) w
    have hf_ne : f11 w ≠ 0 := f11_ne_zero w
    field_simp [hden_ne, hf_ne] <;> ring
  let d : ℕ → ℂ := fun n => (tpCoeff p n : ℂ) - (c11 p : ℂ) * (c11 n : ℂ)
  have hd0 : d 0 = 0 := by simp [d, tpCoeff, c11_zero]
  have hd1 : d 1 = 0 := by
    dsimp [d, tpCoeff]
    have hp_ndvd1 : ¬ p ∣ 1 := hp.out.not_dvd_one
    rw [if_neg hp_ndvd1, mul_one, c11_one]
    simp
  obtain ⟨B, hB_pos, hB⟩ := c11_exp_bound
  have hbd : ∀ n : ℕ, ‖d n‖ ≤ ((1 + (p : ℝ) + ‖(c11 p : ℂ)‖) * B) * ((2 ^ p : ℝ)) ^ n := by
    intro n
    dsimp [d, tpCoeff]
    have h1 : ‖(c11 (p * n) : ℂ)‖ ≤ B * (2 ^ p : ℝ) ^ n := by
      simpa [pow_mul] using hB (p * n)
    have h2n : (2 : ℝ) ^ n ≤ (2 ^ p : ℝ) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left n hp.out.pos)
    have h2 : ‖if p ∣ n then (p : ℂ) * (c11 (n / p) : ℂ) else 0‖ ≤ (p : ℝ) * B * (2 ^ p : ℝ) ^ n := by
      split_ifs with hdiv
      · have hle : n / p ≤ n := Nat.div_le_self n p
        have hpow : (2 : ℝ) ^ (n / p) ≤ (2 ^ p : ℝ) ^ n :=
          (pow_le_pow_right₀ (by norm_num) hle).trans h2n
        rw [norm_mul, Complex.norm_natCast]
        calc (p : ℝ) * ‖(c11 (n / p) : ℂ)‖
            ≤ (p : ℝ) * (B * (2 : ℝ) ^ (n / p)) := mul_le_mul_of_nonneg_left (hB (n / p)) (Nat.cast_nonneg p)
          _ ≤ (p : ℝ) * (B * (2 ^ p : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB_pos.le) (Nat.cast_nonneg p)
          _ = (p : ℝ) * B * (2 ^ p : ℝ) ^ n := by ring
      · rw [norm_zero]; positivity
    have h3 : ‖(c11 p : ℂ) * (c11 n : ℂ)‖ ≤ ‖(c11 p : ℂ)‖ * B * (2 ^ p : ℝ) ^ n := by
      rw [norm_mul]
      calc ‖(c11 p : ℂ)‖ * ‖(c11 n : ℂ)‖
          ≤ ‖(c11 p : ℂ)‖ * (B * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
        _ ≤ ‖(c11 p : ℂ)‖ * (B * (2 ^ p : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2n hB_pos.le) (norm_nonneg _)
        _ = ‖(c11 p : ℂ)‖ * B * (2 ^ p : ℝ) ^ n := by ring
    push_cast
    have htri1 := norm_sub_le ((c11 (p * n) : ℂ) + (if p ∣ n then (p : ℂ) * (c11 (n / p) : ℂ) else 0))
      ((c11 p : ℂ) * (c11 n : ℂ))
    have htri2 := norm_add_le (c11 (p * n) : ℂ) (if p ∣ n then (p : ℂ) * (c11 (n / p) : ℂ) else 0)
    linarith
  obtain ⟨Y₁, C₁, hY₁_pos, hC₁_pos, hTail⟩ :=
    series_tail_sq_bound d hd0 hd1 (by positivity) (by positivity) hbd
  obtain ⟨Y₀, hY₀_pos, hLow⟩ := f11C_norm_ge_half_qOf
  have hdiff_has : ∀ w : ℍ,
      HasSum (fun n : ℕ => d n * (qOf (w : ℂ)) ^ n)
        (Tp_f11 p w - (c11 p : ℂ) * f11 w) := by
    intro w
    have h1 := Tp_f11_hasSum p w
    have h2 := (f11_hasSum w).mul_left (c11 p : ℂ)
    have h2' : HasSum (fun n : ℕ => ((c11 p : ℂ) * (c11 n : ℂ)) * (qOf (w : ℂ)) ^ n)
        ((c11 p : ℂ) * f11 w) :=
      h2.congr_fun fun n => by unfold Function.Periodic.qParam qOf; simp; ring
    simpa [d, sub_mul] using h1.sub h2'
  have hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h (w : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 4 * C₁
    have hK_pos : 0 < K := by positivity
    let Y : ℝ := max Y₀ (max Y₁ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨Y, fun w hw => ?_⟩
    have hw0 : Y₀ ≤ w.im := le_trans (le_max_left _ _) hw
    have hw1 : Y₁ ≤ w.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw_exp : -Real.log (ε / K) / (2 * Real.pi) < w.im := by
      have h1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)
      linarith
    have hnum := hTail w hw1 (Tp_f11 p w - (c11 p : ℂ) * f11 w) (hdiff_has w)
    have hden := hLow w hw0
    have hq_pos : 0 < ‖qOf (w : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (w : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK_pos)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hw_exp
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    dsimp [h]
    rw [Tp_f11C_eq p, f11C_eq, norm_div]
    rw [f11C_eq] at hden
    calc ‖Tp_f11 p w - (c11 p : ℂ) * f11 w‖ / ‖f11 w‖
        ≤ (C₁ * ‖qOf (w : ℂ)‖ ^ 2) / ((1 / 2 : ℝ) * ‖qOf (w : ℂ)‖) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * C₁ * ‖qOf (w : ℂ)‖ := by field_simp [hq_pos.ne']
      _ < 2 * C₁ * (ε / K) := mul_lt_mul_of_pos_left hq_lt (by positivity)
      _ = ε / 2 := by dsimp [K]; field_simp [hC₁_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h ((ModularGroup.S • w : ℍ) : ℂ)‖ < ε := by
    intro ε hε
    obtain ⟨Y_inf, hY_inf⟩ := hinf ε hε
    refine ⟨11 * max Y_inf 1, fun w hw => ?_⟩
    let w11 : ℍ := heckeDivPt 11 0 w
    have hw11_im : w11.im = w.im / 11 := by
      change (((w : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)).im = w.im / 11
      rw [Int.cast_zero, add_zero, Nat.cast_ofNat, div_eq_mul_inv,
        ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      change w.im * 11⁻¹ = w.im / 11
      ring
    have hw_ne : (w : ℂ) ≠ 0 := fun h0 => w.im_pos.ne' (by simpa using congrArg Complex.im h0)
    have hf11_ne : f11 w11 ≠ 0 := f11_ne_zero w11
    have hS_eq : h ((ModularGroup.S • w : ℍ) : ℂ) = h (w11 : ℂ) := by
      dsimp [h]
      rw [Tp_f11C_eq p, Tp_f11C_eq p, f11C_eq, f11C_eq]
      erw [Tp_f11_S p hp11 w, f11_S_div11 w]
      change (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * Tp_f11 p w11 -
          (c11 p : ℂ) * (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 w11)) /
          (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 w11) =
        (Tp_f11 p w11 - (c11 p : ℂ) * f11 w11) / f11 w11
      field_simp [hw_ne, hf11_ne] <;> ring
    rw [hS_eq]
    exact hY_inf w11 (by rw [hw11_im]; linarith [le_max_left Y_inf 1])
  have hzero_all := gamma0_11_cusp_vanishing_zero h hd hinv hinf hzero z
  dsimp [h] at hzero_all
  rw [Tp_f11C_eq p, f11C_eq] at hzero_all
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hzero_all).resolve_right (f11_ne_zero z))

theorem c11_good_prime_mul_relation (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) (n : ℕ) :
    c11 (p * n) + (if p ∣ n then (p : ℤ) * c11 (n / p) else 0) = c11 p * c11 n := by
  let d : ℕ → ℂ := fun k => (tpCoeff p k : ℂ) - (c11 p : ℂ) * (c11 k : ℂ)
  have hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun k : ℕ => d k * q ^ k) := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact (summable_nat_add_iff 1).mp (by simp [summable_zero])
    · have hq_norm : 0 < ‖q‖ ∧ ‖q‖ < 1 :=
        ⟨norm_pos_iff.mpr hq0, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩
      let y : ℝ := -Real.log ‖q‖ / (2 * Real.pi)
      have hy : 0 < y := by
        have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq_norm.1 hq_norm.2
        have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
        exact div_pos (by linarith) hpi
      let x : ℝ := Complex.arg q / (2 * Real.pi)
      let z : ℍ := ⟨(x : ℂ) + Complex.I * (y : ℂ), by
        change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im
        simp [Complex.add_im, Complex.mul_im]; exact hy⟩
      have hqz : qOf (z : ℂ) = q := by
        dsimp [qOf, z]
        have hArg : 2 * ↑Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)) =
            (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          dsimp [x, y]
          calc 2 * ↑Real.pi * Complex.I * ((↑(Complex.arg q / (2 * Real.pi)) : ℂ) +
                  Complex.I * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ))
              = 2 * ↑Real.pi * (Complex.I * Complex.I) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by ring
            _ = 2 * ↑Real.pi * (-1) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by rw [hI]
            _ = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
                  push_cast; field_simp [hpi]
        rw [hArg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq_norm.1]
        exact Complex.norm_mul_exp_arg_mul_I q
      have h1 := (Tp_f11_hasSum p z).summable
      have h2 := ((f11_hasSum z).mul_left (c11 p : ℂ)).summable
      have hSub := h1.sub h2
      refine hSub.congr fun k => ?_
      have hqp : Function.Periodic.qParam 1 (z : ℂ) = qOf (z : ℂ) := by
        unfold Function.Periodic.qParam qOf; simp
      dsimp [d]
      rw [hqp, hqz]
      ring
  have hzero : ∀ q ∈ Metric.ball (0 : ℂ) 1, ∑' k : ℕ, d k * q ^ k = 0 := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · have h0 : (fun k : ℕ => d k * (0 : ℂ) ^ k) = fun _ => 0 := by
        funext k
        cases k with
        | zero => simp [d, tpCoeff, c11_zero]
        | succ k => simp
      rw [h0, tsum_zero]
    · have hq_norm : 0 < ‖q‖ ∧ ‖q‖ < 1 :=
        ⟨norm_pos_iff.mpr hq0, by simpa [Metric.mem_ball, dist_zero_right] using hq⟩
      let y : ℝ := -Real.log ‖q‖ / (2 * Real.pi)
      have hy : 0 < y := by
        have hlog : Real.log ‖q‖ < 0 := Real.log_neg hq_norm.1 hq_norm.2
        have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
        exact div_pos (by linarith) hpi
      let x : ℝ := Complex.arg q / (2 * Real.pi)
      let z : ℍ := ⟨(x : ℂ) + Complex.I * (y : ℂ), by
        change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im
        simp [Complex.add_im, Complex.mul_im]; exact hy⟩
      have hqz : qOf (z : ℂ) = q := by
        dsimp [qOf, z]
        have hArg : 2 * ↑Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)) =
            (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          dsimp [x, y]
          calc 2 * ↑Real.pi * Complex.I * ((↑(Complex.arg q / (2 * Real.pi)) : ℂ) +
                  Complex.I * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ))
              = 2 * ↑Real.pi * (Complex.I * Complex.I) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by ring
            _ = 2 * ↑Real.pi * (-1) * (↑(-Real.log ‖q‖ / (2 * Real.pi)) : ℂ) +
                  2 * ↑Real.pi * (↑(Complex.arg q / (2 * Real.pi)) : ℂ) * Complex.I := by rw [hI]
            _ = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * Complex.I := by
                  push_cast; field_simp [hpi]
        rw [hArg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq_norm.1]
        exact Complex.norm_mul_exp_arg_mul_I q
      rw [← hqz]
      have h1 := Tp_f11_hasSum p z
      have h2 := (f11_hasSum z).mul_left (c11 p : ℂ)
      have hSub := h1.summable.tsum_sub h2.summable
      rw [h1.tsum_eq, h2.tsum_eq] at hSub
      have hqp : Function.Periodic.qParam 1 (z : ℂ) = qOf (z : ℂ) := by
        unfold Function.Periodic.qParam qOf; simp
      have hSub' : (∑' k : ℕ, d k * qOf (z : ℂ) ^ k) =
          Tp_f11 p z - (c11 p : ℂ) * f11 z := by
        rw [← hSub]
        refine tsum_congr fun k => ?_
        dsimp [d]
        rw [hqp]
        ring
      rw [hSub', Tp_f11_eq p hp11 z, sub_self]
  have hd_zero := eq_zero_of_tsum_ball_eq_zero d hsum hzero n
  have hdZ : ((tpCoeff p n - c11 p * c11 n : ℤ) : ℂ) = 0 := by
    dsimp [d] at hd_zero
    push_cast
    exact hd_zero
  have h0 : tpCoeff p n - c11 p * c11 n = 0 :=
    Int.cast_injective (hdZ.trans Int.cast_zero.symm)
  dsimp [tpCoeff] at h0
  exact sub_eq_zero.mp h0

theorem c11_good_prime_rec (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) (k : ℕ) (hk : 2 ≤ k) :
    c11 (p ^ k) = c11 p * c11 (p ^ (k - 1)) - (p : ℤ) * c11 (p ^ (k - 2)) := by
  have hrel := c11_good_prime_mul_relation p hp11 (p ^ (k - 1))
  have hk1 : p * p ^ (k - 1) = p ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hdiv : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
  have hquot : p ^ (k - 1) / p = p ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ', Nat.mul_div_right _ hp.out.pos]
  rw [hk1, if_pos hdiv, hquot] at hrel
  linarith

private lemma c11_good_prime_pow_mul (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) :
    ∀ (k n : ℕ), (p ^ k).Coprime n → c11 (p ^ k * n) = c11 (p ^ k) * c11 n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro n hcop
      cases k with
      | zero => simp [c11_one]
      | succ k =>
          cases k with
          | zero =>
              have hndvd : ¬ p ∣ n := by
                intro hpn
                have hpp : p ∣ p ^ (0 + 1) := by simp
                exact hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hpp hpn)
              have hrel := c11_good_prime_mul_relation p hp11 n
              rw [if_neg hndvd, add_zero] at hrel
              rw [pow_one]
              exact hrel
          | succ m =>
              have hrel := c11_good_prime_mul_relation p hp11 (p ^ (m + 1) * n)
              have hmul_eq : p * (p ^ (m + 1) * n) = p ^ (m + 2) * n := by
                rw [← mul_assoc, ← pow_succ']
              have hdvd : p ∣ p ^ (m + 1) * n := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) n
              have hquot : (p ^ (m + 1) * n) / p = p ^ m * n := by
                rw [pow_succ', mul_assoc, Nat.mul_div_right _ hp.out.pos]
              rw [hmul_eq, if_pos hdvd, hquot] at hrel
              have hcop1 : (p ^ (m + 1)).Coprime n :=
                hcop.coprime_dvd_left (Nat.pow_dvd_pow p (by omega))
              have hcop0 : (p ^ m).Coprime n :=
                hcop.coprime_dvd_left (Nat.pow_dvd_pow p (by omega))
              rw [ih (m + 1) (by omega) n hcop1, ih m (by omega) n hcop0] at hrel
              have hrec := c11_good_prime_rec p hp11 (m + 2) (by omega)
              simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl] at hrec
              calc c11 (p ^ (m + 2) * n)
                  = c11 p * (c11 (p ^ (m + 1)) * c11 n) - (p : ℤ) * (c11 (p ^ m) * c11 n) := by
                      linarith
                _ = (c11 p * c11 (p ^ (m + 1)) - (p : ℤ) * c11 (p ^ m)) * c11 n := by ring
                _ = c11 (p ^ (m + 2)) * c11 n := by rw [← hrec]

theorem c11_mul_coprime : ∀ m n : ℕ, m.Coprime n → c11 (m * n) = c11 m * c11 n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro n hcop
      cases m with
      | zero => simp [c11_zero]
      | succ m0 =>
          cases m0 with
          | zero => simp [c11_one]
          | succ m1 =>
              set m := m1 + 2
              have hm_ne : m ≠ 0 := by omega
              let p := m.minFac
              have hp : p.Prime := Nat.minFac_prime (by omega)
              haveI : Fact p.Prime := ⟨hp⟩
              have hpdvd : p ∣ m := Nat.minFac_dvd m
              let k := m.factorization p
              have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hm_ne).mp hpdvd
              let a := p ^ k
              let b := m / a
              have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
              have ha_pos : 0 < a := pow_pos hp.pos k
              have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
              have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
              have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
              have hcop_ab : a.Coprime b := (Nat.coprime_ordCompl hp hm_ne).pow_left k
              have hcop_an : a.Coprime n := hcop.coprime_dvd_left ha_dvd
              have hcop_bn : b.Coprime n := hcop.coprime_dvd_left (hab ▸ dvd_mul_left b a)
              by_cases hp11 : p = 11
              · have ha_11 : a = 11 ^ k := by dsimp only [a]; rw [hp11]
                have h11_pow_mul : ∀ t r : ℕ, 1 ≤ t → c11 (11 ^ t * r) = c11 r := by
                  intro t r ht
                  induction t with
                  | zero => omega
                  | succ t' iht =>
                      cases t' with
                      | zero => simpa using c11_eleven_mul r
                      | succ t'' =>
                          rw [pow_succ', mul_assoc, c11_eleven_mul]
                          exact iht (by omega)
                rw [← hab, ha_11, mul_assoc, h11_pow_mul k (b * n) hk, h11_pow_mul k b hk]
                by_cases hb1 : b = 1
                · rw [hb1, one_mul, c11_one, one_mul]
                · have hb_lt : b < m := by
                    rw [← hab]
                    exact lt_mul_of_one_lt_left hb_pos ha_gt1
                  exact ih b hb_lt n hcop_bn
              · by_cases hb1 : b = 1
                · have hma : m = p ^ k := by rw [← hab, hb1, mul_one]
                  rw [hma]
                  exact c11_good_prime_pow_mul p hp11 k n (hma ▸ hcop)
                · have hb_gt1 : 1 < b := by omega
                  have ha_lt : a < m := by
                    rw [← hab]; exact lt_mul_of_one_lt_right ha_pos hb_gt1
                  have hb_lt : b < m := by
                    rw [← hab]; exact lt_mul_of_one_lt_left hb_pos ha_gt1
                  have hcop_a_bn : a.Coprime (b * n) := hcop_ab.mul_right hcop_an
                  rw [← hab, mul_assoc, ih a ha_lt (b * n) hcop_a_bn, ih b hb_lt n hcop_bn,
                    ih a ha_lt b hcop_ab, mul_assoc]

/-! ### Part 4C: Unconditional 1-Dimensionality and Uniqueness of `S₂(Γ₀(11))` -/

/-- **Uniqueness and 1-Dimensionality Principle for `S₂(Γ₀(11))`**:
Any holomorphic weight-2 cusp form `g` for `Γ₀(11)` satisfying the Fricke involution
is uniquely determined by its first Fourier coefficient: `g = a(1) • f₁₁`. -/
theorem gamma0_11_cusp_form_unique
    (g : ℍ → ℂ) (gC : ℂ → ℂ)
    (hgC_eq : ∀ z : ℍ, gC (z : ℂ) = g z)
    (hgC_diff : DifferentiableOn ℂ gC {w : ℂ | 0 < w.im})
    (hg_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g z)
    (hg_S : ∀ (z : ℍ),
      g (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g (heckeDivPt 11 0 z))
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤ A * r ^ n)
    (h_hasSum : ∀ z : ℍ, HasSum (fun n => a n * (qOf (z : ℂ)) ^ n) (g z))
    (z : ℍ) :
    g z = a 1 * f11 z := by
  let c : ℂ := a 1
  let d : ℕ → ℂ := fun n => a n - c * (c11 n : ℂ)
  have hd0 : d 0 = 0 := by simp [d, ha0, c11_zero]
  have hd1 : d 1 = 0 := by dsimp [d, c]; simp [c11_one]
  obtain ⟨B, hB_pos, hB⟩ := c11_exp_bound
  let R : ℝ := max r 2
  have hR_pos : 0 < R := lt_of_lt_of_le hr (le_max_left r 2)
  have hr_le_R : r ≤ R := le_max_left r 2
  have h2_le_R : (2 : ℝ) ≤ R := le_max_right r 2
  have hbd' : ∀ n : ℕ, ‖d n‖ ≤ (A + ‖c‖ * B) * R ^ n := by
    intro n
    dsimp [d]
    have h1 : ‖a n‖ ≤ A * R ^ n :=
      (hbd n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr_le_R n) hA.le)
    have h2 : ‖c * (c11 n : ℂ)‖ ≤ ‖c‖ * B * R ^ n := by
      rw [norm_mul]
      have hpow : (2 : ℝ) ^ n ≤ R ^ n := pow_le_pow_left₀ (by norm_num) h2_le_R n
      calc ‖c‖ * ‖(c11 n : ℂ)‖
          ≤ ‖c‖ * (B * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)
        _ ≤ ‖c‖ * (B * R ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB_pos.le) (norm_nonneg _)
        _ = ‖c‖ * B * R ^ n := by ring
    calc ‖a n - c * (c11 n : ℂ)‖
        ≤ ‖a n‖ + ‖c * (c11 n : ℂ)‖ := norm_sub_le _ _
      _ ≤ A * R ^ n + ‖c‖ * B * R ^ n := add_le_add h1 h2
      _ = (A + ‖c‖ * B) * R ^ n := by ring
  have hA' : 0 < A + ‖c‖ * B + 1 := by positivity
  have hbd'' : ∀ n : ℕ, ‖d n‖ ≤ (A + ‖c‖ * B + 1) * R ^ n := fun n =>
    (hbd' n).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨Y₁, C₁, hY₁_pos, hC₁_pos, hTail⟩ :=
    series_tail_sq_bound d hd0 hd1 hA' hR_pos hbd''
  obtain ⟨Y₀, hY₀_pos, hLow⟩ := f11C_norm_ge_half_qOf
  have hdiff_has : ∀ w : ℍ,
      HasSum (fun n : ℕ => d n * (qOf (w : ℂ)) ^ n) (g w - c * f11 w) := by
    intro w
    have h1 := h_hasSum w
    have h2 := (f11_hasSum w).mul_left c
    have h2' : HasSum (fun n : ℕ => (c * (c11 n : ℂ)) * (qOf (w : ℂ)) ^ n) (c * f11 w) :=
      h2.congr_fun fun n => by unfold Function.Periodic.qParam qOf; simp; ring
    simpa [d, sub_mul] using h1.sub h2'
  let h : ℂ → ℂ := fun w => (gC w - c * f11C w) / f11C w
  have hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im} :=
    (hgC_diff.sub (f11C_differentiableOn.const_mul c)).div f11C_differentiableOn
      fun w hw => f11C_ne_zero hw
  have hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (w : ℍ),
      h (((γ : SL(2, ℤ)) • w : ℍ) : ℂ) = h (w : ℂ) := by
    intro γ w
    dsimp [h]
    rw [hgC_eq, hgC_eq, f11C_eq, f11C_eq]
    erw [hg_Gamma0 γ w, f11_Gamma0 γ w]
    have hden_ne : slDenom (γ : SL(2, ℤ)) w ≠ 0 := slDenom_ne_zero_hecke (γ : SL(2, ℤ)) w
    have hf_ne : f11 w ≠ 0 := f11_ne_zero w
    field_simp [hden_ne, hf_ne] <;> ring
  have hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h (w : ℂ)‖ < ε := by
    intro ε hε
    let K : ℝ := 4 * C₁
    have hK_pos : 0 < K := by positivity
    let Y : ℝ := max Y₀ (max Y₁ (-Real.log (ε / K) / (2 * Real.pi) + 1))
    refine ⟨Y, fun w hw => ?_⟩
    have hw0 : Y₀ ≤ w.im := le_trans (le_max_left _ _) hw
    have hw1 : Y₁ ≤ w.im := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw)
    have hw_exp : -Real.log (ε / K) / (2 * Real.pi) < w.im := by
      have h1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw)
      linarith
    have hnum := hTail w hw1 (g w - c * f11 w) (hdiff_has w)
    have hden := hLow w hw0
    have hq_pos : 0 < ‖qOf (w : ℂ)‖ := by rw [qOf_norm]; exact Real.exp_pos _
    have hq_lt : ‖qOf (w : ℂ)‖ < ε / K := by
      rw [qOf_norm, ← Real.exp_log (div_pos hε hK_pos)]
      apply Real.exp_lt_exp.mpr
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      have hmul := (div_lt_iff₀' hpi).mp hw_exp
      have him : (w : ℂ).im = w.im := rfl
      rw [him]; linarith
    dsimp [h]
    rw [hgC_eq, f11C_eq, norm_div]
    rw [f11C_eq] at hden
    calc ‖g w - c * f11 w‖ / ‖f11 w‖
        ≤ (C₁ * ‖qOf (w : ℂ)‖ ^ 2) / ((1 / 2 : ℝ) * ‖qOf (w : ℂ)‖) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * C₁ * ‖qOf (w : ℂ)‖ := by field_simp [hq_pos.ne']
      _ < 2 * C₁ * (ε / K) := mul_lt_mul_of_pos_left hq_lt (by positivity)
      _ = ε / 2 := by dsimp [K]; field_simp [hC₁_pos.ne']; ring
      _ < ε := half_lt_self hε
  have hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ w : ℍ, Y ≤ w.im → ‖h ((ModularGroup.S • w : ℍ) : ℂ)‖ < ε := by
    intro ε hε
    obtain ⟨Y_inf, hY_inf⟩ := hinf ε hε
    refine ⟨11 * max Y_inf 1, fun w hw => ?_⟩
    let w11 : ℍ := heckeDivPt 11 0 w
    have hw11_im : w11.im = w.im / 11 := by
      change (((w : ℂ) + ((0 : ℤ) : ℂ)) / ((11 : ℕ) : ℂ)).im = w.im / 11
      rw [Int.cast_zero, add_zero, Nat.cast_ofNat, div_eq_mul_inv,
        ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      change w.im * 11⁻¹ = w.im / 11
      ring
    have hw_ne : (w : ℂ) ≠ 0 := fun h0 => w.im_pos.ne' (by simpa using congrArg Complex.im h0)
    have hf11_ne : f11 w11 ≠ 0 := f11_ne_zero w11
    have hS_eq : h ((ModularGroup.S • w : ℍ) : ℂ) = h (w11 : ℂ) := by
      dsimp [h]
      rw [hgC_eq, hgC_eq, f11C_eq, f11C_eq]
      erw [hg_S w, f11_S_div11 w]
      change (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * g w11 -
          c * (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 w11)) /
          (-(1 / 11 : ℂ) * (w : ℂ) ^ 2 * f11 w11) =
        (g w11 - c * f11 w11) / f11 w11
      field_simp [hw_ne, hf11_ne] <;> ring
    rw [hS_eq]
    exact hY_inf w11 (by rw [hw11_im]; linarith [le_max_left Y_inf 1])
  have hzero_all := gamma0_11_cusp_vanishing_zero h hd hinv hinf hzero z
  dsimp [h] at hzero_all
  rw [hgC_eq, f11C_eq] at hzero_all
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hzero_all).resolve_right (f11_ne_zero z))

/-- The vector space of weight-2 cusp forms on `Γ₀(11)` is spanned by `f₁₁`. -/
theorem gamma0_11_cusp_form_span
    (g : ℍ → ℂ) (gC : ℂ → ℂ)
    (hgC_eq : ∀ z : ℍ, gC (z : ℂ) = g z)
    (hgC_diff : DifferentiableOn ℂ gC {w : ℂ | 0 < w.im})
    (hg_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g z)
    (hg_S : ∀ (z : ℍ),
      g (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g (heckeDivPt 11 0 z))
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤ A * r ^ n)
    (h_hasSum : ∀ z : ℍ, HasSum (fun n => a n * (qOf (z : ℂ)) ^ n) (g z)) :
    ∃ c : ℂ, ∀ z : ℍ, g z = c * f11 z :=
  ⟨a 1, fun z => gamma0_11_cusp_form_unique g gC hgC_eq hgC_diff hg_Gamma0 hg_S a ha0 hA hr hbd h_hasSum z⟩

/-- Any two weight-2 cusp forms on `Γ₀(11)` are linearly dependent. -/
theorem gamma0_11_cusp_forms_linearly_dependent
    (g₁ g₂ : ℍ → ℂ) (g₁C g₂C : ℂ → ℂ)
    (hg₁C_eq : ∀ z : ℍ, g₁C (z : ℂ) = g₁ z)
    (hg₂C_eq : ∀ z : ℍ, g₂C (z : ℂ) = g₂ z)
    (hg₁C_diff : DifferentiableOn ℂ g₁C {w : ℂ | 0 < w.im})
    (hg₂C_diff : DifferentiableOn ℂ g₂C {w : ℂ | 0 < w.im})
    (hg₁_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g₁ ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g₁ z)
    (hg₂_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g₂ ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g₂ z)
    (hg₁_S : ∀ (z : ℍ),
      g₁ (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g₁ (heckeDivPt 11 0 z))
    (hg₂_S : ∀ (z : ℍ),
      g₂ (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g₂ (heckeDivPt 11 0 z))
    (a₁ a₂ : ℕ → ℂ) (ha₁_0 : a₁ 0 = 0) (ha₂_0 : a₂ 0 = 0)
    {A₁ r₁ A₂ r₂ : ℝ} (hA₁ : 0 < A₁) (hr₁ : 0 < r₁) (hA₂ : 0 < A₂) (hr₂ : 0 < r₂)
    (hbd₁ : ∀ n : ℕ, ‖a₁ n‖ ≤ A₁ * r₁ ^ n)
    (hbd₂ : ∀ n : ℕ, ‖a₂ n‖ ≤ A₂ * r₂ ^ n)
    (h_hasSum₁ : ∀ z : ℍ, HasSum (fun n => a₁ n * (qOf (z : ℂ)) ^ n) (g₁ z))
    (h_hasSum₂ : ∀ z : ℍ, HasSum (fun n => a₂ n * (qOf (z : ℂ)) ^ n) (g₂ z))
    (z : ℍ) :
    a₂ 1 * g₁ z = a₁ 1 * g₂ z := by
  have h1 := gamma0_11_cusp_form_unique g₁ g₁C hg₁C_eq hg₁C_diff hg₁_Gamma0 hg₁_S a₁ ha₁_0 hA₁ hr₁ hbd₁ h_hasSum₁ z
  have h2 := gamma0_11_cusp_form_unique g₂ g₂C hg₂C_eq hg₂C_diff hg₂_Gamma0 hg₂_S a₂ ha₂_0 hA₂ hr₂ hbd₂ h_hasSum₂ z
  rw [h1, h2]
  ring

/-- A weight-2 cusp form on `Γ₀(11)` with vanishing first Fourier coefficient is identically zero. -/
theorem gamma0_11_cusp_form_eq_zero_of_a1_zero
    (g : ℍ → ℂ) (gC : ℂ → ℂ)
    (hgC_eq : ∀ z : ℍ, gC (z : ℂ) = g z)
    (hgC_diff : DifferentiableOn ℂ gC {w : ℂ | 0 < w.im})
    (hg_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g z)
    (hg_S : ∀ (z : ℍ),
      g (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g (heckeDivPt 11 0 z))
    (a : ℕ → ℂ) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤ A * r ^ n)
    (h_hasSum : ∀ z : ℍ, HasSum (fun n => a n * (qOf (z : ℂ)) ^ n) (g z))
    (z : ℍ) :
    g z = 0 := by
  have h := gamma0_11_cusp_form_unique g gC hgC_eq hgC_diff hg_Gamma0 hg_S a ha0 hA hr hbd h_hasSum z
  rw [h, ha1, zero_mul]

end Imscribing.Millennium.TrilatticeBSD

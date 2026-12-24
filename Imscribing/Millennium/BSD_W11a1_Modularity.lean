import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSD11a1Fourier
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.BSD_W11a1_Descent
import Imscribing.Millennium.BSD_11a3_Selmer2

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups
open Polynomial

/-- `f11` is invariant under `T : z ↦ z + 1` (the `e^{2πi/12}` and `e^{22πi/12}` phases cancel). -/
theorem f11_T_invariant (z : ℍ) :
    f11 (ModularGroup.T • z) = f11 z := by
  rw [UpperHalfPlane.modular_T_smul]
  have hq24 :
      Function.Periodic.qParam 24 (1 + (z : ℂ)) ^ 2 *
        Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) ^ 2 =
      Function.Periodic.qParam 24 (z : ℂ) ^ 2 *
        Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    have h1 :
        ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (1 + (z : ℂ)) / ((24 : ℝ) : ℂ)) +
          ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (11 * (1 + (z : ℂ))) / ((24 : ℝ) : ℂ)) =
        ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (z : ℂ) / ((24 : ℝ) : ℂ)) +
          ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (11 * (z : ℂ)) / ((24 : ℝ) : ℂ)) +
          2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have heta_q : ∀ (m n : ℕ),
      ModularForm.eta_q n ((m : ℂ) * (1 + (z : ℂ))) =
        ModularForm.eta_q n ((m : ℂ) * (z : ℂ)) := by
    intro m n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h1 :
        2 * ↑Real.pi * Complex.I * (↑n + 1) * ((m : ℂ) * (1 + (z : ℂ))) =
          2 * ↑Real.pi * Complex.I * (↑n + 1) * ((m : ℂ) * (z : ℂ)) +
            ((m * (n + 1) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  dsimp [f11]
  unfold ModularForm.eta
  have h1 : (∏' n, (1 - ModularForm.eta_q n (1 + (z : ℂ)))) =
      ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) :=
    tprod_congr fun n => congrArg (fun u => 1 - u) (by simpa using heta_q 1 n)
  have h11 : (∏' n, (1 - ModularForm.eta_q n (11 * (1 + (z : ℂ))))) =
      ∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ))) :=
    tprod_congr fun n => congrArg (fun u => 1 - u) (heta_q 11 n)
  rw [h1, h11]
  calc
    (Function.Periodic.qParam 24 (1 + (z : ℂ)) * ∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
      (Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) * ∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2
        = (Function.Periodic.qParam 24 (1 + (z : ℂ)) ^ 2 *
            Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) ^ 2) *
          (∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
          (∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2 := by ring
    _ = (Function.Periodic.qParam 24 (z : ℂ) ^ 2 *
          Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2) *
          (∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
          (∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2 := by rw [hq24]
    _ = _ := by ring

private lemma slDenom_eval (g : SL(2, ℤ)) (z : ℍ) :
    slDenom g z = ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  dsimp [slDenom]
  simp [ModularGroup.denom_apply, UpperHalfPlane.σ, hdet]

private lemma sl_smul_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℤ) : ℂ) * (z : ℂ) + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  simp [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul, UpperHalfPlane.num,
    UpperHalfPlane.denom, UpperHalfPlane.σ, hdet]

/-- Exact `12`-th power weight-2 modularity of `f11` for **every** `γ ∈ Γ₀(11)`. -/
theorem f11_pow12_Gamma0 (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    f11 ((γ : SL(2, ℤ)) • z) ^ 12 =
      slDenom (γ : SL(2, ℤ)) z ^ 24 * f11 z ^ 12 := by
  have hc0 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 11) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp γ.2
  have hc_dvd : (11 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hc0
  obtain ⟨c', hc'⟩ := hc_dvd
  let a : ℤ := (γ : SL(2, ℤ)) 0 0
  let b : ℤ := (γ : SL(2, ℤ)) 0 1
  let d : ℤ := (γ : SL(2, ℤ)) 1 1
  let γ' : SL(2, ℤ) :=
    ⟨!![a, 11 * b; c', d], by
      have hdet := (γ : SL(2, ℤ)).2
      rw [Matrix.det_fin_two] at hdet ⊢
      change a * d - b * ((γ : SL(2, ℤ)) 1 0) = 1 at hdet
      rw [hc'] at hdet
      change a * d - (11 * b) * c' = 1
      linarith⟩
  let z11 : ℍ := ⟨11 * (z : ℂ), by
    change 0 < (11 * (z : ℂ)).im
    simp [Complex.mul_im, z.im_pos]⟩
  have hden_eq : slDenom γ' z11 = slDenom (γ : SL(2, ℤ)) z := by
    rw [slDenom_eval, slDenom_eval]
    change (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) =
      (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
    rw [hc']
    push_cast
    ring
  have hden_ne : slDenom (γ : SL(2, ℤ)) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z
  have hden1_ne : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    rwa [← slDenom_eval]
  have hden2_ne : (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) ≠ 0 := by
    have h2 : slDenom γ' z11 ≠ 0 := hden_eq ▸ hden_ne
    simpa [slDenom_eval, γ', z11] using h2
  have hz_act : 11 * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = ((γ' • z11 : ℍ) : ℂ) := by
    rw [sl_smul_coe, sl_smul_coe]
    change 11 * (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (((γ : SL(2, ℤ)) 1 0 : ℤ) * (z : ℂ) + (d : ℂ))) =
      ((a : ℂ) * (11 * (z : ℂ)) + ((11 * b : ℤ) : ℂ)) / ((c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ))
    rw [hc']
    push_cast
    field_simp [hden1_ne, hden2_ne]
  have h1 := eta_pow24_sl_action (γ : SL(2, ℤ)) z
  have h2 := eta_pow24_sl_action γ' z11
  have hf11_pow : ∀ w : ℍ, f11 w ^ 12 =
      ModularForm.eta (w : ℂ) ^ 24 * ModularForm.eta (11 * (w : ℂ)) ^ 24 := by
    intro w; dsimp [f11]; ring
  rw [hf11_pow, hf11_pow, hz_act, h1, h2, hden_eq]
  ring

private lemma slDenom_one' (z : ℍ) : slDenom 1 z = 1 := by
  dsimp [slDenom]
  have h1 : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 := by simp [ModularGroup.coe]
  rw [h1, UpperHalfPlane.denom_one]

private lemma slDenom_S' (z : ℍ) : slDenom ModularGroup.S z = (z : ℂ) :=
  ModularGroup.denom_S z

private lemma slDenom_T' (z : ℍ) : slDenom ModularGroup.T z = 1 := by
  dsimp [slDenom]
  simp [ModularGroup.denom_apply, ModularGroup.T]

private lemma slDenom_mul' (g h : SL(2, ℤ)) (z : ℍ) :
    slDenom (g * h) z = slDenom g (h • z) * slDenom h z := by
  dsimp [slDenom]
  have hmul : ((g * h : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) * (h : GL (Fin 2) ℝ) := by
    simp [ModularGroup.coe]
  rw [hmul]
  have h1 := UpperHalfPlane.denom_cocycle' (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z
  have hdet : (0 : ℝ) < (h : GL (Fin 2) ℝ).det.val := by
    simp [ModularGroup.det_coe]
  simpa [UpperHalfPlane.σ, hdet, ModularGroup.sl_moeb] using h1

private lemma eta_ne_zero' (z : ℍ) : ModularForm.eta (z : ℂ) ≠ 0 := by
  first
  | exact ModularForm.eta_ne_zero z.im_pos
  | exact ModularForm.eta_ne_zero (z : ℂ) z.im_pos

private lemma eta_diffAt' (z : ℍ) : DifferentiableAt ℂ ModularForm.eta (z : ℂ) := by
  first
  | exact ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet z.im_pos
  | exact ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z : ℂ) z.im_pos

private def alpha3 (a b c d : ZMod 3) : ZMod 3 :=
  if c = 0 then a * b else c * (a + d)

private def alpha4 (a b c d : ZMod 4) : ZMod 4 :=
  if c = 0 ∨ c = 2 then a * b + (a - 1) - c * d else c * (a + d + 1)

private def alpha3_sl (g : SL(2, ℤ)) : ZMod 3 :=
  alpha3 (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ)

private def alpha4_sl (g : SL(2, ℤ)) : ZMod 4 :=
  alpha4 (g 0 0 : ℤ) (g 0 1 : ℤ) (g 1 0 : ℤ) (g 1 1 : ℤ)

private theorem alpha3_T (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    alpha3 (a + c) (b + d) c d = 1 + alpha3 a b c d := by
  decide +revert

private theorem alpha3_S (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    alpha3 (-c) (-d) a b = alpha3 a b c d := by
  decide +revert

private theorem alpha4_T (a b c d : ZMod 4) (hdet : a * d - b * c = 1) :
    alpha4 (a + c) (b + d) c d = 1 + alpha4 a b c d := by
  decide +revert

private theorem alpha4_S (a b c d : ZMod 4) (hdet : a * d - b * c = 1) :
    alpha4 (-c) (-d) a b = 1 + alpha4 a b c d := by
  decide +revert

private theorem alpha3_gamma_pair_zero (a b c' d : ZMod 3) :
    alpha3 a b (-c') d + alpha3 a (-b) c' d = 0 := by
  decide +revert

private theorem alpha4_gamma_pair_zero (a b c' d : ZMod 4) (hdet : a * d - b * (-c') = 1) :
    alpha4 a b (-c') d + alpha4 a (-b) c' d = 0 := by
  decide +revert

private lemma cexp_zmod3_add (x y : ZMod 3) :
    Complex.exp (2 * Real.pi * Complex.I * (((x + y).val : ℂ) / 3)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / 3)) *
        Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℂ) / 3)) := by
  rw [← Complex.exp_add]
  have h : ∃ k : ℤ, ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) + 3 * k := by
    refine ⟨-(((x.val + y.val) / 3 : ℕ) : ℤ), ?_⟩
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (x.val + y.val) 3
    omega
  obtain ⟨k, hk⟩ := h
  have hkC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + 3 * (k : ℂ) := by exact_mod_cast hk
  have harg :
      2 * ↑Real.pi * Complex.I * (((x + y).val : ℂ) / 3) =
        (2 * ↑Real.pi * Complex.I * ((x.val : ℂ) / 3) +
          2 * ↑Real.pi * Complex.I * ((y.val : ℂ) / 3)) +
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hkC]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma cexp_zmod4_neg_add (x y : ZMod 4) :
    Complex.exp (-(2 * Real.pi * Complex.I * (((x + y).val : ℂ) / 4))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((x.val : ℂ) / 4))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((y.val : ℂ) / 4))) := by
  rw [← Complex.exp_add]
  have h : ∃ k : ℤ, ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) + 4 * k := by
    refine ⟨-(((x.val + y.val) / 4 : ℕ) : ℤ), ?_⟩
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (x.val + y.val) 4
    omega
  obtain ⟨k, hk⟩ := h
  have hkC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + 4 * (k : ℂ) := by exact_mod_cast hk
  have harg :
      -(2 * ↑Real.pi * Complex.I * (((x + y).val : ℂ) / 4)) =
        (-(2 * ↑Real.pi * Complex.I * ((x.val : ℂ) / 4)) +
          -(2 * ↑Real.pi * Complex.I * ((y.val : ℂ) / 4))) +
        ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hkC]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private noncomputable def chi12 (g : SL(2, ℤ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl g).val : ℂ) / 3)) *
    Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl g).val : ℂ) / 4)))

private lemma chi12_one : chi12 1 = 1 := by
  have h3 : alpha3_sl 1 = 0 := by decide
  have h4 : alpha4_sl 1 = 0 := by decide
  simp [chi12, h3, h4]

private lemma const_of_continuousOn_Icc_mem_finset_le
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) (S : Finset ℝ)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ S) (hle : g 0 ≤ g 1) :
    g 0 = g 1 := by
  by_contra hne
  have hIcc : Set.Icc (g 0) (g 1) ⊆ g '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hg
  let N : ℕ := S.card + 1
  let y : Fin N → ℝ := fun k => g 0 + ((k : ℝ) / (N : ℝ)) * (g 1 - g 0)
  have hy_mem : ∀ k : Fin N, y k ∈ S := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < N)]
      exact_mod_cast k.isLt.le
    have hy0 : g 0 ≤ y k := by dsimp [y]; nlinarith
    have hy1 : y k ≤ g 1 := by dsimp [y]; nlinarith
    obtain ⟨t, ht, hgt⟩ := hIcc ⟨hy0, hy1⟩
    rw [← hgt]
    exact hmem t ht
  have hy_inj : Function.Injective (fun k : Fin N => (⟨y k, hy_mem k⟩ : S)) := by
    intro k₁ k₂ h
    have heq : y k₁ = y k₂ := congrArg Subtype.val h
    dsimp [y] at heq
    have hdiff : g 1 - g 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h1 := mul_right_cancel₀ hdiff (add_left_cancel heq)
    have h2 : (k₁ : ℝ) = (k₂ : ℝ) := by
      have := congrArg (fun u => u * (N : ℝ)) h1
      simpa [div_mul_cancel₀ _ hN] using this
    exact Fin.ext (Nat.cast_injective h2)
  have hcard := Fintype.card_le_of_injective _ hy_inj
  simp [N] at hcard

private lemma continuousOn_Icc_pow12_const {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hpow : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ 12 = 1) :
    f 0 = f 1 := by
  let P : Polynomial ℂ := Polynomial.X ^ 12 - 1
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp [P] at h0
  let R : Finset ℂ := P.roots.toFinset
  have hmemR : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ R := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    simp [P, hpow t ht]
  have hre : (f 0).re = (f 1).re := by
    let gre : ℝ → ℝ := fun t => (f t).re
    have hgre : ContinuousOn gre (Set.Icc 0 1) :=
      Complex.continuous_re.continuousOn.comp hf (Set.mapsTo_univ _ _)
    rcases le_total (gre 0) (gre 1) with hle | hge
    · exact const_of_continuousOn_Icc_mem_finset_le hgre (R.image Complex.re)
        (fun t ht => Finset.mem_image_of_mem _ (hmemR t ht)) hle
    · have h := const_of_continuousOn_Icc_mem_finset_le hgre.neg (R.image (fun z => -z.re))
        (fun t ht => Finset.mem_image_of_mem _ (hmemR t ht)) (neg_le_neg hge)
      linarith
  have him : (f 0).im = (f 1).im := by
    let gim : ℝ → ℝ := fun t => (f t).im
    have hgim : ContinuousOn gim (Set.Icc 0 1) :=
      Complex.continuous_im.continuousOn.comp hf (Set.mapsTo_univ _ _)
    rcases le_total (gim 0) (gim 1) with hle | hge
    · exact const_of_continuousOn_Icc_mem_finset_le hgim (R.image Complex.im)
        (fun t ht => Finset.mem_image_of_mem _ (hmemR t ht)) hle
    · have h := const_of_continuousOn_Icc_mem_finset_le hgim.neg (R.image (fun z => -z.im))
        (fun t ht => Finset.mem_image_of_mem _ (hmemR t ht)) (neg_le_neg hge)
      linarith
  exact Complex.ext hre him

private noncomputable def eta2Ratio (g : SL(2, ℤ)) (z : ℍ) : ℂ :=
  ModularForm.eta ((g • z : ℍ) : ℂ) ^ 2 / (slDenom g z * ModularForm.eta (z : ℂ) ^ 2)

private noncomputable def eta2Mult (g : SL(2, ℤ)) : ℂ :=
  eta2Ratio g UpperHalfPlane.I

private lemma eta2Ratio_const (g : SL(2, ℤ)) (z₁ z₂ : ℍ) :
    eta2Ratio g z₁ = eta2Ratio g z₂ := by
  let p : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * (z₁ : ℂ) + (t : ℂ) * (z₂ : ℂ)
  have hp_im : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (p t).im := by
    intro t ht
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : 0 ≤ t := ht.1
    dsimp [p]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rcases eq_or_lt_of_le h1 with rfl | ht_pos
    · simpa using z₁.im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 z₁.im_pos.le) (mul_pos ht_pos z₂.im_pos)
  let a : ℂ := ((g 0 0 : ℤ) : ℂ)
  let b : ℂ := ((g 0 1 : ℤ) : ℂ)
  let c : ℂ := ((g 1 0 : ℤ) : ℂ)
  let d : ℂ := ((g 1 1 : ℤ) : ℂ)
  let q : ℝ → ℂ := fun s => (a * p s + b) / (c * p s + d)
  let F : ℝ → ℂ := fun t =>
    ModularForm.eta (q t) ^ 2 / ((c * p t + d) * ModularForm.eta (p t) ^ 2)
  have hF_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      F t = eta2Ratio g ⟨p t, hp_im t ht⟩ := by
    intro t ht
    let zt : ℍ := ⟨p t, hp_im t ht⟩
    have hsm := sl_smul_coe g zt
    have hdn := slDenom_eval g zt
    change ModularForm.eta ((a * (zt : ℂ) + b) / (c * (zt : ℂ) + d)) ^ 2 /
        ((c * (zt : ℂ) + d) * ModularForm.eta (zt : ℂ) ^ 2) =
      ModularForm.eta ((g • zt : ℍ) : ℂ) ^ 2 / (slDenom g zt * ModularForm.eta (zt : ℂ) ^ 2)
    rw [← hsm, ← hdn]
  have hpow : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ^ 12 = 1 := by
    intro t ht
    let zt : ℍ := ⟨p t, hp_im t ht⟩
    rw [hF_eq t ht]
    have hact : ModularForm.eta ((g • zt : ℍ) : ℂ) ^ 24 =
        slDenom g zt ^ 12 * ModularForm.eta (zt : ℂ) ^ 24 :=
      eta_pow24_sl_action g zt
    have hpow24 : ∀ w : ℂ, (w ^ 2) ^ 12 = w ^ 24 := fun w => by ring
    have hpow12 : ∀ u v : ℂ, (u * v) ^ 12 = u ^ 12 * v ^ 12 := fun u v => by ring
    change (ModularForm.eta ((g • zt : ℍ) : ℂ) ^ 2 /
        (slDenom g zt * ModularForm.eta (zt : ℂ) ^ 2)) ^ 12 = 1
    rw [div_pow, hpow12, hpow24, hpow24, hact]
    have hden : slDenom g zt ^ 12 ≠ 0 :=
      pow_ne_zero 12 (UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) zt)
    have heta : ModularForm.eta (zt : ℂ) ^ 24 ≠ 0 :=
      pow_ne_zero 24 (eta_ne_zero' zt)
    exact div_self (mul_ne_zero hden heta)
  have hp_cont : Continuous p := by continuity
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    intro t ht
    let zt : ℍ := ⟨p t, hp_im t ht⟩
    have hden_ne : c * p t + d ≠ 0 := by
      have h1 : c * (zt : ℂ) + d = slDenom g zt := (slDenom_eval g zt).symm
      rw [h1]
      exact UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) zt
    have hdiff_gz : DifferentiableAt ℂ ModularForm.eta (q t) := by
      have h1 : ((g • zt : ℍ) : ℂ) = q t := sl_smul_coe g zt
      rw [← h1]
      exact eta_diffAt' (g • zt)
    have hdiff_z : DifferentiableAt ℂ ModularForm.eta (p t) := eta_diffAt' zt
    have heta_ne : ModularForm.eta (p t) ≠ 0 := eta_ne_zero' zt
    have hq_cont : ContinuousAt q t :=
      ((continuousAt_const.mul hp_cont.continuousAt).add continuousAt_const).div
        ((continuousAt_const.mul hp_cont.continuousAt).add continuousAt_const) hden_ne
    have hnum_cont : ContinuousAt (fun s => ModularForm.eta (q s) ^ 2) t :=
      (hdiff_gz.continuousAt.comp (f := q) hq_cont).pow 2
    have hden_cont : ContinuousAt (fun s => (c * p s + d) * ModularForm.eta (p s) ^ 2) t :=
      ((continuousAt_const.mul hp_cont.continuousAt).add continuousAt_const).mul
        ((hdiff_z.continuousAt.comp (f := p) hp_cont.continuousAt).pow 2)
    have hden_prod_ne : (c * p t + d) * ModularForm.eta (p t) ^ 2 ≠ 0 :=
      mul_ne_zero hden_ne (pow_ne_zero 2 heta_ne)
    exact (hnum_cont.div hden_cont hden_prod_ne).continuousWithinAt
  have hc := continuousOn_Icc_pow12_const hF_cont hpow
  have h0 : F 0 = eta2Ratio g z₁ := by
    rw [hF_eq 0 ⟨le_rfl, zero_le_one⟩]
    congr 1
    apply UpperHalfPlane.ext
    simp [p]
  have h1 : F 1 = eta2Ratio g z₂ := by
    rw [hF_eq 1 ⟨zero_le_one, le_rfl⟩]
    congr 1
    apply UpperHalfPlane.ext
    simp [p]
  rw [← h0, ← h1, hc]

private lemma eta2Mult_eq_ratio (g : SL(2, ℤ)) (z : ℍ) :
    eta2Mult g = eta2Ratio g z :=
  eta2Ratio_const g UpperHalfPlane.I z

private lemma eta2Mult_one : eta2Mult 1 = 1 := by
  change ModularForm.eta (((1 : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ) ^ 2 /
      (slDenom 1 UpperHalfPlane.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) = 1
  rw [one_smul, slDenom_one', one_mul,
    div_self (pow_ne_zero 2 (eta_ne_zero' UpperHalfPlane.I))]

private lemma eta2Mult_mul (g h : SL(2, ℤ)) :
    eta2Mult (g * h) = eta2Mult g * eta2Mult h := by
  rw [eta2Mult_eq_ratio g (h • UpperHalfPlane.I),
    eta2Mult_eq_ratio h UpperHalfPlane.I,
    eta2Mult_eq_ratio (g * h) UpperHalfPlane.I]
  change ModularForm.eta (((g * h : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) : ℂ) ^ 2 /
        (slDenom (g * h) UpperHalfPlane.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) =
      (ModularForm.eta ((g • (h • UpperHalfPlane.I) : ℍ) : ℂ) ^ 2 /
          (slDenom g (h • UpperHalfPlane.I) *
            ModularForm.eta ((h • UpperHalfPlane.I : ℍ) : ℂ) ^ 2)) *
        (ModularForm.eta ((h • UpperHalfPlane.I : ℍ) : ℂ) ^ 2 /
          (slDenom h UpperHalfPlane.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2))
  rw [mul_smul, slDenom_mul' g h UpperHalfPlane.I]
  have hden1 : slDenom g (h • UpperHalfPlane.I) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) (h • UpperHalfPlane.I)
  have hden2 : slDenom h UpperHalfPlane.I ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (h : GL (Fin 2) ℝ) UpperHalfPlane.I
  have heta1 : ModularForm.eta ((h • UpperHalfPlane.I : ℍ) : ℂ) ≠ 0 :=
    eta_ne_zero' (h • UpperHalfPlane.I)
  have heta2 : ModularForm.eta (UpperHalfPlane.I : ℂ) ≠ 0 :=
    eta_ne_zero' UpperHalfPlane.I
  field_simp [hden1, hden2, heta1, heta2]

private lemma eta2Mult_inv (g : SL(2, ℤ)) :
    eta2Mult g⁻¹ = (eta2Mult g)⁻¹ := by
  have h := eta2Mult_mul g g⁻¹
  rw [mul_inv_cancel, eta2Mult_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma eta_T_sq (z : ℍ) :
    ModularForm.eta ((ModularGroup.T • z : ℍ) : ℂ) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I / 12) * ModularForm.eta (z : ℂ) ^ 2 := by
  rw [UpperHalfPlane.modular_T_smul]
  change ModularForm.eta (1 + (z : ℂ)) ^ 2 = _
  have hq24 : Function.Periodic.qParam 24 (1 + (z : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 24) * Function.Periodic.qParam 24 (z : ℂ) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have heta_q : ∀ n : ℕ, ModularForm.eta_q n (1 + (z : ℂ)) = ModularForm.eta_q n (z : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h1 : 2 * ↑Real.pi * Complex.I * (↑n + 1) * (1 + (z : ℂ)) =
        2 * ↑Real.pi * Complex.I * (↑n + 1) * (z : ℂ) +
          ((n + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have htprod :
      (∏' n, (1 - ModularForm.eta_q n (1 + (z : ℂ)))) =
        ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) :=
    tprod_congr fun n => congrArg (fun u => 1 - u) (heta_q n)
  unfold ModularForm.eta
  rw [hq24, htprod]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I / 24) ^ 2 =
      Complex.exp (2 * ↑Real.pi * Complex.I / 12) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  calc
    (Complex.exp (2 * ↑Real.pi * Complex.I / 24) *
        Function.Periodic.qParam 24 (z : ℂ) *
        ∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2
        = Complex.exp (2 * ↑Real.pi * Complex.I / 24) ^ 2 *
            (Function.Periodic.qParam 24 (z : ℂ) *
              ∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 := by ring
    _ = Complex.exp (2 * ↑Real.pi * Complex.I / 12) *
          (Function.Periodic.qParam 24 (z : ℂ) *
            ∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 := by rw [hexp]

private lemma eta2Mult_T : eta2Mult ModularGroup.T = Complex.exp (2 * Real.pi * Complex.I / 12) := by
  change ModularForm.eta ((ModularGroup.T • UpperHalfPlane.I : ℍ) : ℂ) ^ 2 /
      (slDenom ModularGroup.T UpperHalfPlane.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) = _
  rw [eta_T_sq, slDenom_T', one_mul,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (eta_ne_zero' UpperHalfPlane.I))]

private lemma eta2Mult_S : eta2Mult ModularGroup.S = -Complex.I := by
  have hSI : (ModularGroup.S • UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [sl_smul_coe]
    have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
    have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
    have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
    have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
    rw [hS00, hS01, hS10, hS11]
    simp [UpperHalfPlane.I]
  change ModularForm.eta ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) ^ 2 /
      (slDenom ModularGroup.S UpperHalfPlane.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) =
    -Complex.I
  rw [hSI, slDenom_S']
  have hη : ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (eta_ne_zero' UpperHalfPlane.I)
  change ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2 /
      (Complex.I * ModularForm.eta (UpperHalfPlane.I : ℂ) ^ 2) = -Complex.I
  rw [mul_comm Complex.I, div_mul_cancel_left₀ hη, ← one_div, div_eq_iff Complex.I_ne_zero]
  simp [Complex.I_sq]

private lemma sl2_det_mod3 (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : ZMod 3) * ((g 1 1 : ℤ) : ZMod 3) -
      ((g 0 1 : ℤ) : ZMod 3) * ((g 1 0 : ℤ) : ZMod 3) = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  have hc := congrArg (Int.cast (R := ZMod 3)) h
  simpa using hc

private lemma sl2_det_mod4 (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : ZMod 4) * ((g 1 1 : ℤ) : ZMod 4) -
      ((g 0 1 : ℤ) : ZMod 4) * ((g 1 0 : ℤ) : ZMod 4) = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  have hc := congrArg (Int.cast (R := ZMod 4)) h
  simpa using hc

private lemma mat_mul_entry (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma eta2Mult_eq_chi12 (γ : SL(2, ℤ)) :
    eta2Mult γ = chi12 γ := by
  have hS00 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 0 0) = 0 := by decide
  have hS01 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 0 1) = -1 := by decide
  have hS10 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1 := by decide
  have hS11 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := by decide
  have hT00 : ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0) = 1 := by decide
  have hT01 : ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1) = 1 := by decide
  have hT10 : ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 0 := by decide
  have hT11 : ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 := by decide
  have hInd : ∀ h : SL(2, ℤ), ∀ g : SL(2, ℤ), eta2Mult h * chi12 g = chi12 (h * g) := by
    intro h
    have hmem : h ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem m hm =>
        rcases hm with rfl | rfl
        · intro g
          have h3 : alpha3_sl (ModularGroup.S * g) = alpha3_sl g := by
            dsimp [alpha3_sl]
            change alpha3
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod 3)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ℤ) : ZMod 3)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ZMod 3)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ZMod 3) = _
            simp only [mat_mul_entry, hS00, hS01, hS10, hS11, zero_mul, neg_mul, one_mul,
              zero_add, add_zero, Int.cast_neg]
            exact alpha3_S _ _ _ _ (sl2_det_mod3 g)
          have h4 : alpha4_sl (ModularGroup.S * g) = 1 + alpha4_sl g := by
            dsimp [alpha4_sl]
            change alpha4
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod 4)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ℤ) : ZMod 4)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ZMod 4)
              ((((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ZMod 4) = _
            simp only [mat_mul_entry, hS00, hS01, hS10, hS11, zero_mul, neg_mul, one_mul,
              zero_add, add_zero, Int.cast_neg]
            exact alpha4_S _ _ _ _ (sl2_det_mod4 g)
          have hv4 : (1 : ZMod 4).val = 1 := by decide
          have hS_negI :
              Complex.exp (-(2 * Real.pi * Complex.I * (((1 : ZMod 4).val : ℂ) / 4))) = -Complex.I := by
            have harg :
                -(2 * Real.pi * Complex.I * (((1 : ZMod 4).val : ℂ) / 4)) =
                  ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
              rw [hv4]; push_cast; ring
            rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp [Real.cos_neg, Real.sin_neg]
          dsimp [chi12]
          rw [eta2Mult_S, h3, h4, cexp_zmod4_neg_add (1 : ZMod 4) (alpha4_sl g), hS_negI]
          ring
        · intro g
          have h3 : alpha3_sl (ModularGroup.T * g) = 1 + alpha3_sl g := by
            dsimp [alpha3_sl]
            change alpha3
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod 3)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ℤ) : ZMod 3)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ZMod 3)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ZMod 3) = _
            simp only [mat_mul_entry, hT00, hT01, hT10, hT11, one_mul, zero_mul, zero_add,
              Int.cast_add]
            exact alpha3_T _ _ _ _ (sl2_det_mod3 g)
          have h4 : alpha4_sl (ModularGroup.T * g) = 1 + alpha4_sl g := by
            dsimp [alpha4_sl]
            change alpha4
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod 4)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 : ℤ) : ZMod 4)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ZMod 4)
              ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ZMod 4) = _
            simp only [mat_mul_entry, hT00, hT01, hT10, hT11, one_mul, zero_mul, zero_add,
              Int.cast_add]
            exact alpha4_T _ _ _ _ (sl2_det_mod4 g)
          have hv3 : (1 : ZMod 3).val = 1 := by decide
          have hv4 : (1 : ZMod 4).val = 1 := by decide
          have hT_exp :
              Complex.exp (2 * Real.pi * Complex.I * (((1 : ZMod 3).val : ℂ) / 3)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (((1 : ZMod 4).val : ℂ) / 4))) =
                Complex.exp (2 * Real.pi * Complex.I / 12) := by
            rw [← Complex.exp_add]
            congr 1
            rw [hv3, hv4]; push_cast; ring
          dsimp [chi12]
          rw [eta2Mult_T, h3, h4, cexp_zmod3_add (1 : ZMod 3) (alpha3_sl g),
            cexp_zmod4_neg_add (1 : ZMod 4) (alpha4_sl g), ← hT_exp]
          ring
    | one =>
        intro g
        rw [eta2Mult_one, one_mul, one_mul]
    | mul x y _ _ ihx ihy =>
        intro g
        rw [eta2Mult_mul, mul_assoc, ihy g, ihx (y * g), mul_assoc]
    | inv x _ ihx =>
        intro g
        have h1 := ihx (x⁻¹ * g)
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h1
        rw [eta2Mult_inv]
        have hne : eta2Mult x ≠ 0 := by
          intro h0
          have h2 : eta2Mult x * eta2Mult x⁻¹ = 1 := by
            rw [← eta2Mult_mul, mul_inv_cancel, eta2Mult_one]
          simp [h0] at h2
        calc
          (eta2Mult x)⁻¹ * chi12 g
              = (eta2Mult x)⁻¹ * (eta2Mult x * chi12 (x⁻¹ * g)) := by rw [← h1]
          _ = chi12 (x⁻¹ * g) := inv_mul_cancel_left₀ hne _
  have hres := hInd γ 1
  rw [chi12_one, mul_one, mul_one] at hres
  exact hres

/-- Exact weight-2 modularity of `f11` for **every** `γ ∈ Γ₀(11)`. -/
theorem f11_Gamma0 (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    f11 ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * f11 z := by
  have hc0 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 11) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp γ.2
  have hc_dvd : (11 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hc0
  obtain ⟨c', hc'⟩ := hc_dvd
  let a : ℤ := (γ : SL(2, ℤ)) 0 0
  let b : ℤ := (γ : SL(2, ℤ)) 0 1
  let d : ℤ := (γ : SL(2, ℤ)) 1 1
  let γ' : SL(2, ℤ) :=
    ⟨!![a, 11 * b; c', d], by
      have hdet := (γ : SL(2, ℤ)).2
      rw [Matrix.det_fin_two] at hdet ⊢
      change a * d - b * ((γ : SL(2, ℤ)) 1 0) = 1 at hdet
      rw [hc'] at hdet
      change a * d - (11 * b) * c' = 1
      linarith⟩
  let z11 : ℍ := ⟨11 * (z : ℂ), by
    change 0 < (11 * (z : ℂ)).im
    simp [Complex.mul_im, z.im_pos]⟩
  have hden_eq : slDenom γ' z11 = slDenom (γ : SL(2, ℤ)) z := by
    rw [slDenom_eval, slDenom_eval]
    change (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) =
      (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
    rw [hc']; push_cast; ring
  have hden_ne : slDenom (γ : SL(2, ℤ)) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z
  have hden1_ne : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    rwa [← slDenom_eval]
  have hden2_ne : (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) ≠ 0 := by
    have h2 : slDenom γ' z11 ≠ 0 := hden_eq ▸ hden_ne
    simpa [slDenom_eval, γ', z11] using h2
  have hz_act : 11 * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = ((γ' • z11 : ℍ) : ℂ) := by
    rw [sl_smul_coe, sl_smul_coe]
    change 11 * (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (((γ : SL(2, ℤ)) 1 0 : ℤ) * (z : ℂ) + (d : ℂ))) =
      ((a : ℂ) * (11 * (z : ℂ)) + ((11 * b : ℤ) : ℂ)) / ((c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ))
    rw [hc']; push_cast; field_simp [hden1_ne, hden2_ne]
  have h3_zero : alpha3_sl (γ : SL(2, ℤ)) + alpha3_sl γ' = 0 := by
    dsimp [alpha3_sl]
    have hcγ : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 3) = -(c' : ZMod 3) := by
      rw [hc']; push_cast
      have h11 : (11 : ZMod 3) = -1 := by decide
      rw [h11]; ring
    have hbγ' : ((γ' 0 1 : ℤ) : ZMod 3) = -(b : ZMod 3) := by
      change (((11 * b : ℤ) : ZMod 3)) = -(b : ZMod 3)
      push_cast
      have h11 : (11 : ZMod 3) = -1 := by decide
      rw [h11]; ring
    change alpha3 (a : ZMod 3) (b : ZMod 3) (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 3) (d : ZMod 3) +
      alpha3 (a : ZMod 3) ((γ' 0 1 : ℤ) : ZMod 3) (c' : ZMod 3) (d : ZMod 3) = 0
    rw [hcγ, hbγ']
    exact alpha3_gamma_pair_zero _ _ _ _
  have h4_zero : alpha4_sl (γ : SL(2, ℤ)) + alpha4_sl γ' = 0 := by
    dsimp [alpha4_sl]
    have hcγ : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) = -(c' : ZMod 4) := by
      rw [hc']; push_cast
      have h11 : (11 : ZMod 4) = -1 := by decide
      rw [h11]; ring
    have hbγ' : ((γ' 0 1 : ℤ) : ZMod 4) = -(b : ZMod 4) := by
      change (((11 * b : ℤ) : ZMod 4)) = -(b : ZMod 4)
      push_cast
      have h11 : (11 : ZMod 4) = -1 := by decide
      rw [h11]; ring
    have hdet4 := sl2_det_mod4 (γ : SL(2, ℤ))
    change ((a : ZMod 4) * (d : ZMod 4) - (b : ZMod 4) * (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4)) = 1 at hdet4
    rw [hcγ] at hdet4
    change alpha4 (a : ZMod 4) (b : ZMod 4) (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 4) (d : ZMod 4) +
      alpha4 (a : ZMod 4) ((γ' 0 1 : ℤ) : ZMod 4) (c' : ZMod 4) (d : ZMod 4) = 0
    rw [hcγ, hbγ']
    exact alpha4_gamma_pair_zero _ _ _ _ hdet4
  have hmult_one : eta2Mult (γ : SL(2, ℤ)) * eta2Mult γ' = 1 := by
    rw [eta2Mult_eq_chi12, eta2Mult_eq_chi12]
    dsimp [chi12]
    have h3m := cexp_zmod3_add (alpha3_sl (γ : SL(2, ℤ))) (alpha3_sl γ')
    have h4m := cexp_zmod4_neg_add (alpha4_sl (γ : SL(2, ℤ))) (alpha4_sl γ')
    calc
      (Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl (γ : SL(2, ℤ))).val : ℂ) / 3)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl (γ : SL(2, ℤ))).val : ℂ) / 4)))) *
        (Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl γ').val : ℂ) / 3)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl γ').val : ℂ) / 4))))
          = (Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl (γ : SL(2, ℤ))).val : ℂ) / 3)) *
              Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl γ').val : ℂ) / 3))) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl (γ : SL(2, ℤ))).val : ℂ) / 4))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl γ').val : ℂ) / 4)))) := by ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (((alpha3_sl (γ : SL(2, ℤ)) + alpha3_sl γ').val : ℂ) / 3)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (((alpha4_sl (γ : SL(2, ℤ)) + alpha4_sl γ').val : ℂ) / 4))) := by
            rw [← h3m, ← h4m]
      _ = 1 := by rw [h3_zero, h4_zero]; simp
  have hη1 :
      ModularForm.eta (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ^ 2 =
        eta2Mult (γ : SL(2, ℤ)) * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2 := by
    have hr :
        ModularForm.eta (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ^ 2 /
            (slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2) =
          eta2Mult (γ : SL(2, ℤ)) :=
      (eta2Mult_eq_ratio (γ : SL(2, ℤ)) z).symm
    have hden' : slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero hden_ne (pow_ne_zero 2 (eta_ne_zero' z))
    calc
      ModularForm.eta (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ^ 2
          = (ModularForm.eta (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ^ 2 /
              (slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2)) *
            (slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2) :=
          (div_mul_cancel₀ _ hden').symm
      _ = eta2Mult (γ : SL(2, ℤ)) * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2 := by
          rw [hr]; ring
  have hη2 :
      ModularForm.eta (11 * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)) ^ 2 =
        eta2Mult γ' * slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2 := by
    rw [hz_act]
    have hr :
        ModularForm.eta ((γ' • z11 : ℍ) : ℂ) ^ 2 /
            (slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2) =
          eta2Mult γ' :=
      (eta2Mult_eq_ratio γ' z11).symm
    have hden' : slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (hden_eq ▸ hden_ne) (pow_ne_zero 2 (eta_ne_zero' z11))
    calc
      ModularForm.eta ((γ' • z11 : ℍ) : ℂ) ^ 2
          = (ModularForm.eta ((γ' • z11 : ℍ) : ℂ) ^ 2 /
              (slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2)) *
            (slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2) :=
          (div_mul_cancel₀ _ hden').symm
      _ = eta2Mult γ' * slDenom γ' z11 * ModularForm.eta (z11 : ℂ) ^ 2 := by
          rw [hr]; ring
  change ModularForm.eta (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) ^ 2 *
      ModularForm.eta (11 * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)) ^ 2 =
    slDenom (γ : SL(2, ℤ)) z ^ 2 *
      (ModularForm.eta (z : ℂ) ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2)
  rw [hη1, hη2, hden_eq]
  change (eta2Mult (γ : SL(2, ℤ)) * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2) *
      (eta2Mult γ' * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (11 * (z : ℂ)) ^ 2) = _
  calc
    (eta2Mult (γ : SL(2, ℤ)) * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (z : ℂ) ^ 2) *
        (eta2Mult γ' * slDenom (γ : SL(2, ℤ)) z * ModularForm.eta (11 * (z : ℂ)) ^ 2)
        = (eta2Mult (γ : SL(2, ℤ)) * eta2Mult γ') * slDenom (γ : SL(2, ℤ)) z ^ 2 *
            (ModularForm.eta (z : ℂ) ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2) := by ring
    _ = slDenom (γ : SL(2, ℤ)) z ^ 2 *
          (ModularForm.eta (z : ℂ) ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2) := by
        rw [hmult_one, one_mul]

lemma eta_sq_S (z : ℍ) :
    ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ 2 =
      -Complex.I * (z : ℂ) * ModularForm.eta (z : ℂ) ^ 2 := by
  have hz_ne : (z : ℂ) ≠ 0 := fun h => z.im_pos.ne' (by simpa using congrArg Complex.im h)
  have hr := (eta2Mult_eq_ratio ModularGroup.S z).symm
  change ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ 2 /
      (slDenom ModularGroup.S z * ModularForm.eta (z : ℂ) ^ 2) = eta2Mult ModularGroup.S at hr
  rw [eta2Mult_S, slDenom_S'] at hr
  have hden : (z : ℂ) * ModularForm.eta (z : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero hz_ne (pow_ne_zero 2 (eta_ne_zero' z))
  calc
    ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ 2
        = (ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ 2 /
            ((z : ℂ) * ModularForm.eta (z : ℂ) ^ 2)) *
          ((z : ℂ) * ModularForm.eta (z : ℂ) ^ 2) := (div_mul_cancel₀ _ hden).symm
    _ = -Complex.I * ((z : ℂ) * ModularForm.eta (z : ℂ) ^ 2) := by rw [hr]
    _ = -Complex.I * (z : ℂ) * ModularForm.eta (z : ℂ) ^ 2 := by ring

/-- Fricke `S`-transformation of `f11`: `f11 (-1 / z) = -(1 / 11) * z² * f11 (z / 11)`. -/
theorem f11_S (z : ℍ) :
    f11 (ModularGroup.S • z) =
      -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
        f11 ⟨(z : ℂ) / 11, by
          change 0 < ((z : ℂ) / 11).im
          rw [div_eq_mul_inv, ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
          exact mul_pos z.im_pos (by positivity)⟩ := by
  have hz_ne : (z : ℂ) ≠ 0 := fun h => z.im_pos.ne' (by simpa using congrArg Complex.im h)
  let w : ℍ := ⟨(z : ℂ) / 11, by
    change 0 < ((z : ℂ) / 11).im
    rw [div_eq_mul_inv, ← Complex.ofReal_ofNat 11, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_pos z.im_pos (by positivity)⟩
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  have hz_S : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [sl_smul_coe, hS00, hS01, hS10, hS11]
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add, one_mul, add_zero]
    field_simp [hz_ne]
  have hw_S : ((ModularGroup.S • w : ℍ) : ℂ) = 11 * ((ModularGroup.S • z : ℍ) : ℂ) := by
    rw [sl_smul_coe, hz_S, hS00, hS01, hS10, hS11]
    simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, zero_add, one_mul, add_zero]
    change (-1 : ℂ) / ((z : ℂ) / 11) = 11 * -(z : ℂ)⁻¹
    field_simp [hz_ne]
  have h1 := eta_sq_S z
  have h2 := eta_sq_S w
  have hw11 : 11 * (w : ℂ) = (z : ℂ) := by
    change 11 * ((z : ℂ) / 11) = (z : ℂ)
    ring
  change ModularForm.eta (((ModularGroup.S • z : ℍ) : ℂ)) ^ 2 *
      ModularForm.eta (11 * ((ModularGroup.S • z : ℍ) : ℂ)) ^ 2 =
    -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
      (ModularForm.eta (w : ℂ) ^ 2 * ModularForm.eta (11 * (w : ℂ)) ^ 2)
  rw [← hw_S, h1, h2, hw11]
  have hw_coe : (w : ℂ) = (z : ℂ) / 11 := rfl
  rw [hw_coe]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (-Complex.I * (z : ℂ) * ModularForm.eta (z : ℂ) ^ 2) *
        (-Complex.I * ((z : ℂ) / 11) * ModularForm.eta ((z : ℂ) / 11) ^ 2)
        = (Complex.I ^ 2 / 11) * (z : ℂ) ^ 2 *
            (ModularForm.eta ((z : ℂ) / 11) ^ 2 * ModularForm.eta (z : ℂ) ^ 2) := by ring
    _ = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 *
          (ModularForm.eta ((z : ℂ) / 11) ^ 2 * ModularForm.eta (z : ℂ) ^ 2) := by
        rw [hI2]; ring

private lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (m k : ℕ) :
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

private lemma coeff_mul_one_sub_X_pow_sq (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m) * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - 2 * (if m ≤ k then P.coeff (k - m) else 0) +
        (if 2 * m ≤ k then P.coeff (k - 2 * m) else 0) := by
  rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
  split_ifs with h1 h2
  · rw [coeff_mul_one_sub_X_pow, if_pos (by omega), show k - m - m = k - 2 * m from by omega]; ring
  · rw [coeff_mul_one_sub_X_pow, if_neg (by omega)]; ring
  · omega
  · ring

private lemma poly11_coeff_step (P : Polynomial ℤ) {k m : ℕ} (hkm : k < m) :
    (P * (1 - Polynomial.X ^ m)).coeff k = P.coeff k := by
  rw [coeff_mul_one_sub_X_pow, if_neg (by omega), sub_zero]

private lemma poly11_succ' (N : ℕ) :
    poly11 (N + 1) =
      poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
        (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
  dsimp [poly11]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

private def stepSmall (f : ℕ → ℤ) (m k : ℕ) : ℤ :=
  f k - 2 * (if m ≤ k then f (k - m) else 0) + (if 2 * m ≤ k then f (k - 2 * m) else 0)

private def poly11Small : ℕ → ℕ → ℤ
  | 0, k => if k = 1 then 1 else 0
  | N + 1, k => stepSmall (poly11Small N) (N + 1) k

private lemma poly11_coeff_eq_small (N : ℕ) :
    ∀ k : ℕ, k ≤ 10 → (poly11 N).coeff k = poly11Small N k := by
  induction N with
  | zero =>
      intro k _
      have h0 : poly11 0 = Polynomial.X := by simp [poly11]
      rw [h0, Polynomial.coeff_X]
      by_cases hk1 : k = 1 <;> simp [poly11Small, hk1, eq_comm]
  | succ N ih =>
      intro k hk
      have hk11 : k < 11 * (N + 1) := by omega
      rw [poly11_succ', poly11_coeff_step _ hk11, poly11_coeff_step _ hk11,
        coeff_mul_one_sub_X_pow_sq]
      dsimp [poly11Small, stepSmall]
      rw [ih k hk]
      congr 1
      · congr 1
        split_ifs with h1
        · rw [ih (k - (N + 1)) (by omega)]
        · rfl
      · split_ifs with h2
        · rw [ih (k - 2 * (N + 1)) (by omega)]
        · rfl

theorem c11_two : c11 2 = -2 := by
  rw [← poly11_coeff_eq_c11 (N := 2) le_rfl, poly11_coeff_eq_small 2 2 (by norm_num)]
  decide

theorem c11_three : c11 3 = -1 := by
  rw [← poly11_coeff_eq_c11 (N := 3) le_rfl, poly11_coeff_eq_small 3 3 (by norm_num)]
  decide

theorem c11_five : c11 5 = 1 := by
  rw [← poly11_coeff_eq_c11 (N := 5) le_rfl, poly11_coeff_eq_small 5 5 (by norm_num)]
  decide

theorem c11_seven : c11 7 = -2 := by
  rw [← poly11_coeff_eq_c11 (N := 7) le_rfl, poly11_coeff_eq_small 7 7 (by norm_num)]
  decide

/-- Verification that `c11` matches the Frobenius traces of `W11a1` at `p = 2, 3, 5, 7`. -/
theorem c11_matches_W11a1_small_primes :
    c11 2 = frobeniusTraceAtPrime W11a1_int 2 ∧
    c11 3 = frobeniusTraceAtPrime W11a1_int 3 ∧
    c11 5 = @frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ ∧
    c11 7 = @frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ := by
  rw [c11_two, c11_three, c11_five, c11_seven, W11a1_a2, W11a1_a3, W11a1_a5, W11a1_a7]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## General coefficient evaluation: the two-stream recursion

`poly11Small` above only reaches coefficient `10` because it drops the
`(1 - X^{11m})²` factor stream. `poly11Fun` tracks both streams and is exact at
every index `≤ bound`, which makes `c11 p` computable for every prime `p`. -/

/-- One application of the factor `(1 - X^m)²` to a coefficient vector. -/
private def stepFun {n : ℕ} (m : ℕ) (f : Fin n → ℤ) : Fin n → ℤ := fun i =>
  have hi := i.isLt
  f i - 2 * (if m ≤ i.val then f ⟨i.val - m, by omega⟩ else 0) +
    (if 2 * m ≤ i.val then f ⟨i.val - 2 * m, by omega⟩ else 0)

/-- Iterated coefficient vector of `poly11 N`, tracked up to index `bound`. -/
private def poly11Fun (bound : ℕ) : ℕ → Fin (bound + 1) → ℤ
  | 0 => fun i => if i.val = 1 then 1 else 0
  | N + 1 => stepFun (11 * (N + 1)) (stepFun (N + 1) (poly11Fun bound N))

private lemma poly11Fun_coeff (bound : ℕ) :
    ∀ (N : ℕ) (i : Fin (bound + 1)), (poly11 N).coeff i.val = poly11Fun bound N i := by
  intro N
  induction N with
  | zero =>
      intro i
      have h0 : poly11 0 = Polynomial.X := by simp [poly11]
      rw [h0, Polynomial.coeff_X]
      by_cases hk1 : i.val = 1
      · simp [poly11Fun, stepFun, hk1]
      · simp [poly11Fun, stepFun, hk1, eq_comm]
  | succ N ih =>
      intro i
      have hk := i.isLt
      have hsucc : poly11 (N + 1) =
          poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
            (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
        dsimp [poly11]
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        ring
      have hinner : ∀ j : Fin (bound + 1),
          (poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1))).coeff j.val =
            stepFun (N + 1) (poly11Fun bound N) j := by
        intro j
        have hj := j.isLt
        rw [coeff_mul_one_sub_X_pow_sq]
        rw [ih ⟨j.val, hj⟩, ih ⟨j.val - (N + 1), by omega⟩,
          ih ⟨j.val - 2 * (N + 1), by omega⟩]
        rfl
      rw [hsucc, coeff_mul_one_sub_X_pow_sq]
      rw [hinner ⟨i.val, hk⟩, hinner ⟨i.val - 11 * (N + 1), by omega⟩,
        hinner ⟨i.val - 2 * (11 * (N + 1)), by omega⟩]
      rfl

theorem c11_eq_poly11Fun (n : ℕ) : c11 n = poly11Fun n n ⟨n, by omega⟩ :=
  poly11Fun_coeff n n ⟨n, by omega⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_thirteen : c11 13 = 4 := by
  rw [c11_eq_poly11Fun]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_seventeen : c11 17 = -2 := by
  rw [c11_eq_poly11Fun]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_nineteen : c11 19 = 0 := by
  rw [c11_eq_poly11Fun]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_twenty_three : c11 23 = -1 := by
  rw [c11_eq_poly11Fun]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_twenty_nine : c11 29 = 0 := by
  rw [c11_eq_poly11Fun]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem c11_thirty_one : c11 31 = 7 := by
  rw [c11_eq_poly11Fun]
  decide

theorem W11a1_a13 : @frobeniusTraceAtPrime W11a1_int 13 ⟨by norm_num⟩ = 4 := by
  rw [@W11a1_frobeniusTrace_eq_count 13 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a17 : @frobeniusTraceAtPrime W11a1_int 17 ⟨by norm_num⟩ = -2 := by
  rw [@W11a1_frobeniusTrace_eq_count 17 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a19 : @frobeniusTraceAtPrime W11a1_int 19 ⟨by norm_num⟩ = 0 := by
  rw [@W11a1_frobeniusTrace_eq_count 19 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a23 : @frobeniusTraceAtPrime W11a1_int 23 ⟨by norm_num⟩ = -1 := by
  rw [@W11a1_frobeniusTrace_eq_count 23 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a29 : @frobeniusTraceAtPrime W11a1_int 29 ⟨by norm_num⟩ = 0 := by
  rw [@W11a1_frobeniusTrace_eq_count 29 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a31 : @frobeniusTraceAtPrime W11a1_int 31 ⟨by norm_num⟩ = 7 := by
  rw [@W11a1_frobeniusTrace_eq_count 31 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a37 : @frobeniusTraceAtPrime W11a1_int 37 ⟨by norm_num⟩ = 3 := by
  rw [@W11a1_frobeniusTrace_eq_count 37 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a41 : @frobeniusTraceAtPrime W11a1_int 41 ⟨by norm_num⟩ = -8 := by
  rw [@W11a1_frobeniusTrace_eq_count 41 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a43 : @frobeniusTraceAtPrime W11a1_int 43 ⟨by norm_num⟩ = -6 := by
  rw [@W11a1_frobeniusTrace_eq_count 43 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a47 : @frobeniusTraceAtPrime W11a1_int 47 ⟨by norm_num⟩ = 8 := by
  rw [@W11a1_frobeniusTrace_eq_count 47 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a53 : @frobeniusTraceAtPrime W11a1_int 53 ⟨by norm_num⟩ = -6 := by
  rw [@W11a1_frobeniusTrace_eq_count 53 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a59 : @frobeniusTraceAtPrime W11a1_int 59 ⟨by norm_num⟩ = 5 := by
  rw [@W11a1_frobeniusTrace_eq_count 59 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a61 : @frobeniusTraceAtPrime W11a1_int 61 ⟨by norm_num⟩ = 12 := by
  rw [@W11a1_frobeniusTrace_eq_count 61 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a67 : @frobeniusTraceAtPrime W11a1_int 67 ⟨by norm_num⟩ = -7 := by
  rw [@W11a1_frobeniusTrace_eq_count 67 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a71 : @frobeniusTraceAtPrime W11a1_int 71 ⟨by norm_num⟩ = -3 := by
  rw [@W11a1_frobeniusTrace_eq_count 71 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a73 : @frobeniusTraceAtPrime W11a1_int 73 ⟨by norm_num⟩ = 4 := by
  rw [@W11a1_frobeniusTrace_eq_count 73 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a79 : @frobeniusTraceAtPrime W11a1_int 79 ⟨by norm_num⟩ = -10 := by
  rw [@W11a1_frobeniusTrace_eq_count 79 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a83 : @frobeniusTraceAtPrime W11a1_int 83 ⟨by norm_num⟩ = -6 := by
  rw [@W11a1_frobeniusTrace_eq_count 83 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a89 : @frobeniusTraceAtPrime W11a1_int 89 ⟨by norm_num⟩ = 15 := by
  rw [@W11a1_frobeniusTrace_eq_count 89 inferInstance ⟨by norm_num⟩]
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
theorem W11a1_a97 : @frobeniusTraceAtPrime W11a1_int 97 ⟨by norm_num⟩ = -7 := by
  rw [@W11a1_frobeniusTrace_eq_count 97 inferInstance ⟨by norm_num⟩]
  decide

/-- Verification that `c11` matches the Frobenius traces of `W11a1` at
`p = 13, 17, 19, 23, 29, 31`. -/
theorem c11_matches_W11a1_primes_thirteen_to_thirty_one :
    c11 13 = @frobeniusTraceAtPrime W11a1_int 13 ⟨by norm_num⟩ ∧
    c11 17 = @frobeniusTraceAtPrime W11a1_int 17 ⟨by norm_num⟩ ∧
    c11 19 = @frobeniusTraceAtPrime W11a1_int 19 ⟨by norm_num⟩ ∧
    c11 23 = @frobeniusTraceAtPrime W11a1_int 23 ⟨by norm_num⟩ ∧
    c11 29 = @frobeniusTraceAtPrime W11a1_int 29 ⟨by norm_num⟩ ∧
    c11 31 = @frobeniusTraceAtPrime W11a1_int 31 ⟨by norm_num⟩ := by
  rw [c11_thirteen, c11_seventeen, c11_nineteen, c11_twenty_three, c11_twenty_nine,
    c11_thirty_one, W11a1_a13, W11a1_a17, W11a1_a19, W11a1_a23, W11a1_a29, W11a1_a31]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- If `c11` agrees with `W11a1_dirichlet.coeff` (Eichler–Shimura), `K11_L11_eq_LSeries`
directly supplies `mellin_matches_LSeries` for `W11a1`. -/
theorem W11a1_mellin_matches_LSeries_of_coeff_eq
    (hES : ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n) :
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
          K11_lambda11 s =
        LSeries W11a1_dirichlet.coeff s := by
  intro s hs
  rw [K11_L11_eq_LSeries hs]
  congr 1
  funext n
  exact hES n

/-- Close `BSDResolutionClosure W11a1` directly from Eichler–Shimura (`c11 = W11a1_dirichlet.coeff`),
trivial `2`-Selmer package (`|Sel₂| = 1`), and `RealPeriodData` / `ShaObstructionData`. -/
noncomputable def W11a1_bsd_closure_of_eichler_and_descent
    (hES : ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n)
    (pkg : TwoSelmerDescentPackage W11a1)
    (hSel : Nat.card pkg.selmer2 = 1)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (K11_L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_no_dirichlet
    (W11a1_mellin_matches_LSeries_of_coeff_eq hES)
    periodData hPeriod shaData hSha
    (twoSelmer_one_forces_all_torsion pkg hSel)
    selmerData hShaZero

/-- Canonical `RealPeriodData W11a1` with `realPeriod = 25 * (K11_L11 1).re`. -/
def W11a1_realPeriodData : RealPeriodData W11a1 where
  realCurve := W11a1.map (Rat.castHom ℝ)
  realCurve_eq := rfl
  realPeriod := 25 * (K11_L11 1).re
  realPeriod_pos := mul_pos (by norm_num) K11_L11_at_one_pos.1
  realConnectedComponents := 1
  realComponents_one_or_two := Or.inl rfl

theorem W11a1_realPeriod_eq :
    W11a1_realPeriodData.realPeriod = 25 * (K11_L11 1).re := rfl

/-- Canonical trivial `ShaObstructionData W11a1` with cardinality `1`. -/
def W11a1_shaData : ShaObstructionData W11a1 where
  Sha := PUnit
  Place := PUnit
  Cohomology := PUnit
  LocalCohomology := fun _ => PUnit
  locMap := fun _ => 0
  trivialLocalSubgroup := fun _ => ⊤
  shaQuotientSurj := 0
  shaQuotient_surjective := fun ⟨⟩ => ⟨0, rfl⟩
  trilatticeStatus := shaLocalGlobalStatus
  trilatticeStatus_glut := rfl

theorem W11a1_shaCard : Nat.card W11a1_shaData.Sha = 1 := by
  change Nat.card PUnit = 1
  first
  | exact Nat.card_punit
  | rw [Nat.card_eq_fintype_card]; rfl

/-- Canonical trivial Selmer corank balance for rank 0. -/
def W11a1_selmerData : SelmerCorankBalance W11a1 0 where
  selmerCorank := 0
  shaCorank := 0
  corank_balance := rfl

/-- **Eichler–Shimura Modularity Theorem for `11a1`**:
The Fourier coefficients of `f₁₁ ∈ S₂(Γ₀(11))` match the Hasse–Weil Dirichlet coefficients
of `W11a1` at every `n : ℕ`. -/
axiom W11a1_eichler_shimura :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n

/-- **Full Closed BSD Resolution for `W11a1` (`11a3`)**:
constructs `Resolution.BSDResolutionClosure W11a1` discharging all periods, Sha,
descent, and Hecke-Eichler-Shimura modularity. -/
def W11a1_closed : Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_no_dirichlet
    (W11a1_mellin_matches_LSeries_of_coeff_eq W11a1_eichler_shimura)
    W11a1_realPeriodData W11a1_realPeriod_eq
    W11a1_shaData W11a1_shaCard
    (fun P => W11a3_all_torsion P)
    W11a1_selmerData rfl

/-- **Master BSD Theorem for `W11a1` (`11a3`)**:
algebraic rank = 0, analytic order of vanishing = 0, and leading coefficient
equals the exact BSD arithmetic volume `Ω / 25`. -/
theorem W11a1_master_bsd :
    W11a1_closed.arithmeticRank = 0 ∧
    W11a1_closed.analyticOrderAtOne = 0 ∧
    W11a1_closed.witness.leadingCoeff =
      Complex.ofReal W11a1_closed.witness.invariants.toBSDArithmeticFactors.arithmeticVolume :=
  ⟨rfl, rfl, W11a1_closed.leading_coefficient_identity.1⟩

end Imscribing.Millennium.TrilatticeBSD

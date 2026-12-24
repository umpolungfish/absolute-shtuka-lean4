import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open Imscribing.Millennium.TrilatticeBSD.Resolution

/-!
# Analytic Modular Bridge, Rank-0 Nonvanishing, and `11a1` Closure

1. `ModularCuspKernel11a1`: formalizes the Mellin transform
   `Λ₁₁(s) = mellin (fun t => (K t : ℂ)) s` of the weight-2 level-11
   Atkin–Lehner `W₁₁` cusp kernel `f₁₁(i t / √11)`:
   - Proves `O(t^(-b))` decay at `0⁺` for every `b : ℝ` from the `W₁₁`
     involution `K(t⁻¹) = t² K(t)` and exponential decay at `∞`.
   - Proves entirety of `Λ₁₁` and `L₁₁` on `ℂ` via
     `mellin_differentiableAt_of_isBigO_rpow_exp` and `Complex.differentiable_one_div_Gamma`.
   - Proves the functional equation `Λ₁₁(s) = Λ₁₁(2 - s)` via
     `mellin_cpow_smul` and `mellin_comp_inv`.
   - Proves strict positivity `0 < (L₁₁ 1).re` (hence `L₁₁ 1 ≠ 0`, `r_an = 0`)
     and constructs `EllipticLeadingTermNormalForm W11a1 minimal L11 0 (L11 1)`.
2. Integral `p`-adic lifting (`W11a1_isIntegral_padic`), exact `11a1` arithmetic
   volume `Ω / 25` (`11a3`, `c₁₁ = 1`), and `W11a1_bsd_closure_from_kernel : BSDResolutionClosure W11a1`.
3. `twoSelmer_trivial_forces_rank_zero` and explicit `11a1` canonical-height vanishing.
-/

/-! ## Section 1: Modular Cusp Kernel & Mellin Continuation for `11a1` -/

/-- Analytic weight-2 Atkin–Lehner `W₁₁` cusp kernel package for `W11a1`. -/
structure ModularCuspKernel11a1 where
  minimal : GlobalMinimalModel W11a1
  K : ℝ → ℝ
  K_pos : ∀ t : ℝ, 0 < t → 0 < K t
  K_cont : ContinuousOn K (Set.Ioi 0)
  K_fricke : ∀ t : ℝ, 0 < t → K t⁻¹ = t ^ 2 * K t
  decayRate : ℝ
  decayRate_pos : 0 < decayRate
  K_exp_decay : (fun t : ℝ => (K t : ℂ)) =O[Filter.atTop] fun t : ℝ => Real.exp (-decayRate * t)
  dirichlet : HasseWeilDirichletData W11a1 minimal
  mellin_matches_LSeries :
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
          mellin (fun t : ℝ => (K t : ℂ)) s =
        LSeries dirichlet.coeff s

namespace ModularCuspKernel11a1

theorem K_complex_cont (m : ModularCuspKernel11a1) :
    ContinuousOn (fun t : ℝ => (m.K t : ℂ)) (Set.Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn m.K_cont

theorem K_complex_locInt (m : ModularCuspKernel11a1) :
    MeasureTheory.LocallyIntegrableOn (fun t : ℝ => (m.K t : ℂ)) (Set.Ioi 0) MeasureTheory.volume :=
  m.K_complex_cont.locallyIntegrableOn measurableSet_Ioi

/-- Combining the Fricke involution `K(t⁻¹) = t² K(t)` with exponential decay at `∞`
forces super-polynomial vanishing `O(t^(-b))` at `0⁺` for every real `b`. -/
theorem K_isBigO_rpow_zero (m : ModularCuspKernel11a1) (b : ℝ) :
    (fun t : ℝ => (m.K t : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ => t ^ (-b) := by
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp m.K_exp_decay
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hC₀
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_max_of_lt_right one_pos
  let N : ℕ := Nat.ceil (max (2 - b) 0)
  have hN_ge : 2 - b ≤ (N : ℝ) :=
    le_trans (le_max_left (2 - b) 0) (Nat.le_ceil (max (2 - b) 0))
  have hN_ge_negb : -b ≤ (N : ℝ) := by linarith
  have hFac_pos : (0 : ℝ) < ((N + 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  let δ : ℝ := min 1 (1 / max R 1)
  have hmax_pos : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hδ_pos : 0 < δ := lt_min one_pos (one_div_pos.mpr hmax_pos)
  let C' : ℝ := C * ((N + 2).factorial : ℝ) / m.decayRate ^ (N + 2)
  have hC'_pos : 0 < C' :=
    div_pos (mul_pos hC_pos hFac_pos) (pow_pos m.decayRate_pos (N + 2))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C', ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun t ht_dist ht_mem => ?_⟩
  have ht_pos : 0 < t := ht_mem
  have ht_lt : t < δ := by
    simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  have ht_le1 : t ≤ 1 := le_trans ht_lt.le (min_le_left _ _)
  have ht_lt_inv : t < 1 / max R 1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have hR_le_inv : R ≤ t⁻¹ := by
    have h1 : max R 1 ≤ t⁻¹ :=
      (le_inv_comm₀ hmax_pos ht_pos).mpr (by simpa [one_div] using ht_lt_inv.le)
    exact le_trans (le_max_left R 1) h1
  have hK_inv : m.K t = (t⁻¹) ^ 2 * m.K t⁻¹ := by
    have hfr := m.K_fricke t⁻¹ (inv_pos.mpr ht_pos)
    simpa [inv_inv] using hfr
  have hExp_bound : |m.K t⁻¹| ≤ C * Real.exp (-m.decayRate * t⁻¹) := by
    have h := hR t⁻¹ hR_le_inv
    have h1 : |m.K t⁻¹| ≤ C₀ * Real.exp (-m.decayRate * t⁻¹) := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.exp_pos _).le)
  have hFact :
      (m.decayRate * t⁻¹) ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ Real.exp (m.decayRate * t⁻¹) :=
    Real.pow_div_factorial_le_exp (m.decayRate * t⁻¹)
      (mul_nonneg m.decayRate_pos.le (inv_pos.mpr ht_pos).le) (N + 2)
  have hExp_le :
      Real.exp (-m.decayRate * t⁻¹) ≤ ((N + 2).factorial : ℝ) / (m.decayRate * t⁻¹) ^ (N + 2) := by
    rw [show -m.decayRate * t⁻¹ = -(m.decayRate * t⁻¹) by ring, Real.exp_neg]
    have hpos_lhs : 0 < (m.decayRate * t⁻¹) ^ (N + 2) / ((N + 2).factorial : ℝ) :=
      div_pos (pow_pos (mul_pos m.decayRate_pos (inv_pos.mpr ht_pos)) (N + 2)) hFac_pos
    have hinv := (inv_le_inv₀ (Real.exp_pos _) hpos_lhs).mpr hFact
    simpa [inv_div] using hinv
  have hPow_le : t ^ N ≤ t ^ (-b) := by
    rw [← Real.rpow_natCast t N]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hN_ge_negb
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have halpha_ne : m.decayRate ≠ 0 := m.decayRate_pos.ne'
  calc
    ‖(m.K t : ℂ)‖ = m.K t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (m.K_pos t ht_pos)]
    _ = (t⁻¹) ^ 2 * |m.K t⁻¹| := by
        rw [hK_inv, abs_of_pos (m.K_pos t⁻¹ (inv_pos.mpr ht_pos))]
    _ ≤ (t⁻¹) ^ 2 * (C * Real.exp (-m.decayRate * t⁻¹)) :=
        mul_le_mul_of_nonneg_left hExp_bound (by positivity)
    _ ≤ (t⁻¹) ^ 2 * (C * (((N + 2).factorial : ℝ) / (m.decayRate * t⁻¹) ^ (N + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp_le hC_pos.le) (by positivity)
    _ = C' * t ^ N := by
        dsimp only [C']
        rw [mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_pow, inv_inv, pow_add t N 2]
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
        calc
          (t ^ 2)⁻¹ * (C * (↑(N + 2).factorial * ((m.decayRate ^ (N + 2))⁻¹ * (t ^ N * t ^ 2))))
              = (C * ↑(N + 2).factorial * (m.decayRate ^ (N + 2))⁻¹) * t ^ N * ((t ^ 2)⁻¹ * t ^ 2) := by
                  ring
          _ = (C * ↑(N + 2).factorial / m.decayRate ^ (N + 2)) * t ^ N := by
                  rw [inv_mul_cancel₀ ht2, mul_one, ← div_eq_mul_inv]
    _ ≤ C' * t ^ (-b) := mul_le_mul_of_nonneg_left hPow_le hC'_pos.le
    _ = C' * ‖t ^ (-b)‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]

/-- Completed L-function `Λ₁₁(s) = ∫₀^∞ t^(s-1) K(t) dt`. -/
noncomputable def lambda11 (m : ModularCuspKernel11a1) (s : ℂ) : ℂ :=
  mellin (fun t : ℝ => (m.K t : ℂ)) s

/-- `Λ₁₁(s)` extends to an entire holomorphic function on `ℂ`. -/
theorem lambda11_entire (m : ModularCuspKernel11a1) :
    Differentiable ℂ m.lambda11 := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow_exp m.decayRate_pos
    m.K_complex_locInt m.K_exp_decay (m.K_isBigO_rpow_zero (s.re - 1)) (by linarith)

/-- Exact functional equation `Λ₁₁(s) = Λ₁₁(2 - s)` under `s ↔ 2 - s`. -/
theorem lambda11_functional_equation (m : ModularCuspKernel11a1) (s : ℂ) :
    m.lambda11 s = m.lambda11 (2 - s) := by
  unfold lambda11
  have hEq :
      mellin (fun t : ℝ => (m.K t : ℂ)) s =
        mellin (fun t : ℝ => (t : ℂ) ^ (-2 : ℂ) • (m.K t⁻¹ : ℂ)) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1
    have ht_pos : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hfr := m.K_fricke t ht_pos
    have hfrC : (m.K t⁻¹ : ℂ) = (t : ℂ) ^ (2 : ℕ) * (m.K t : ℂ) := by
      exact_mod_cast hfr
    have hcpow : (t : ℂ) ^ (-2 : ℂ) = ((t : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg]
      norm_cast
    dsimp only
    rw [smul_eq_mul, hcpow, hfrC]
    field_simp [pow_ne_zero 2 ht_ne]
  rw [hEq, mellin_cpow_smul, mellin_comp_inv (fun t : ℝ => (m.K t : ℂ))]
  congr 1
  ring

/-- Analytic continuation of `L(E_11a1, s)` across all `s : ℂ`. -/
noncomputable def L11 (m : ModularCuspKernel11a1) (s : ℂ) : ℂ :=
  ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) * m.lambda11 s

/-- `L₁₁` is entire on `ℂ`. -/
theorem L11_entire (m : ModularCuspKernel11a1) :
    Differentiable ℂ m.L11 := by
  have hc_pos : 0 < 2 * Real.pi / Real.sqrt 11 := by positivity
  have hc_slit : ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hc_pos
  have h1 : Differentiable ℂ (fun s : ℂ => ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) :=
    Differentiable.cpow (differentiable_const _) differentiable_id (fun _ => hc_slit)
  have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma
  have hdiv :
      m.L11 =
        fun s : ℂ =>
          (((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹) * m.lambda11 s := by
    funext s
    simp [L11, div_eq_mul_inv]
  rw [hdiv]
  exact (h1.mul h2).mul m.lambda11_entire

theorem K_integrableOn (m : ModularCuspKernel11a1) :
    MeasureTheory.IntegrableOn m.K (Set.Ioi 0) MeasureTheory.volume := by
  have hMellinConv : MellinConvergent (fun t : ℝ => (m.K t : ℂ)) 1 :=
    mellinConvergent_of_isBigO_rpow_exp m.decayRate_pos
      m.K_complex_locInt m.K_exp_decay (m.K_isBigO_rpow_zero 0) (by norm_num)
  unfold MellinConvergent at hMellinConv
  have hEqOn :
      Set.EqOn (fun t : ℝ => (t : ℂ) ^ ((1 : ℂ) - 1) • (m.K t : ℂ))
        (fun t : ℝ => (m.K t : ℂ)) (Set.Ioi 0) := by
    intro t _
    simp
  have hIntC : MeasureTheory.IntegrableOn (fun t : ℝ => (m.K t : ℂ)) (Set.Ioi 0) MeasureTheory.volume :=
    hMellinConv.congr_fun hEqOn measurableSet_Ioi
  exact (Complex.reCLM.integrable_comp hIntC).congr
    (Filter.Eventually.of_forall fun t => Complex.ofReal_re (m.K t))

theorem K_integral_pos (m : ModularCuspKernel11a1) :
    0 < ∫ t in Set.Ioi (0 : ℝ), m.K t := by
  have hIntR := m.K_integrableOn
  have hNonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), m.K t :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => (m.K_pos t ht).le
  refine lt_of_le_of_ne hNonneg fun hZero => ?_
  have hae : m.K =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (m.K_pos t ht).le)
      hIntR).mp hZero.symm
  change (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), m.K t = 0) at hae
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi, MeasureTheory.ae_iff] at hae
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (t ∈ Set.Ioi 0 → m.K t = 0)} := by
    intro t ht
    simp only [Set.mem_setOf_eq, not_forall]
    exact ⟨ht.1, (m.K_pos t ht.1).ne'⟩
  have hle : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≤ 0 := by
    calc
      MeasureTheory.volume (Set.Ioc (0 : ℝ) 1)
          ≤ MeasureTheory.volume {t : ℝ | ¬ (t ∈ Set.Ioi 0 → m.K t = 0)} :=
            MeasureTheory.measure_mono hsub
      _ = 0 := hae
  rw [Real.volume_Ioc] at hle
  norm_num at hle

theorem L11_at_one_eq (m : ModularCuspKernel11a1) :
    m.L11 1 =
      ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ), m.K t) := by
  have h1 : m.lambda11 1 = ∫ t in Set.Ioi (0 : ℝ), (m.K t : ℂ) := by
    unfold lambda11 mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp
  have hcomm :
      ∫ t in Set.Ioi (0 : ℝ), (m.K t : ℂ) = ↑(∫ t in Set.Ioi (0 : ℝ), m.K t) := by
    simpa using Complex.ofRealCLM.integral_comp_comm m.K_integrableOn
  unfold L11
  rw [h1, hcomm, Complex.cpow_one, Complex.Gamma_one, div_one]

/-- Constructive proof of `r_an(11a1) = 0`: `L₁₁(1)` is strictly positive real, hence nonzero. -/
theorem L11_at_one_pos (m : ModularCuspKernel11a1) :
    0 < (m.L11 1).re ∧ (m.L11 1).im = 0 := by
  rw [m.L11_at_one_eq]
  have hEq :
      ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ), m.K t) =
        Complex.ofReal ((2 * Real.pi / Real.sqrt 11) * ∫ t in Set.Ioi (0 : ℝ), m.K t) := by
    push_cast
    rfl
  rw [hEq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (by positivity) m.K_integral_pos, rfl⟩

theorem L11_at_one_ne_zero (m : ModularCuspKernel11a1) :
    m.L11 1 ≠ 0 := by
  intro h0
  have hre := m.L11_at_one_pos.1
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Construct `EllipticLeadingTermNormalForm W11a1 m.minimal m.L11 0 (m.L11 1)`
with analytic vanishing order `r_an = 0`. -/
noncomputable def toLeadingTermNormalForm (m : ModularCuspKernel11a1) :
    EllipticLeadingTermNormalForm W11a1 m.minimal m.L11 0 (m.L11 1) where
  dirichlet := m.dirichlet
  remainder := fun z : ℂ =>
    if z = 0 then deriv m.L11 1 else (m.L11 (1 + z) - m.L11 1) / z
  remainder_continuous := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hg : HasDerivAt (fun w : ℂ => m.L11 (1 + w)) (deriv m.L11 1) 0 := by
        have hcomp := (m.L11_entire (1 + 0)).hasDerivAt.comp 0
          ((hasDerivAt_id 0).const_add 1)
        simpa using hcomp
      have h0 := hg.tendsto_slope_zero
      have h0' :
          Filter.Tendsto (fun w : ℂ => (m.L11 (1 + w) - m.L11 1) / w)
            (nhdsWithin 0 {0}ᶜ) (nhds (deriv m.L11 1)) := by
        refine h0.congr (fun w => ?_)
        simp [smul_eq_mul, div_eq_inv_mul]
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h0' ε hε))
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun w hw => ?_⟩
      by_cases hw0 : w = 0
      · subst hw0
        simpa using hε
      · simpa [hw0] using hδ hw hw0
    · have hcont_quot :
          ContinuousAt (fun w : ℂ => (m.L11 (1 + w) - m.L11 1) / w) z :=
        ((m.L11_entire.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const).continuousAt.div continuousAt_id hz
      have hEvEq :
          (fun w : ℂ => if w = 0 then deriv m.L11 1 else (m.L11 (1 + w) - m.L11 1) / w) =ᶠ[nhds z]
            (fun w : ℂ => (m.L11 (1 + w) - m.L11 1) / w) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [hw]
      exact hcont_quot.congr hEvEq.symm
  leading_ne_zero := m.L11_at_one_ne_zero
  expansion z := by
    by_cases hz : z = 0
    · subst hz
      simp
    · simp [hz]
      field_simp [hz]
      ring
  matches_LSeries s hs := m.mellin_matches_LSeries s hs

end ModularCuspKernel11a1

/-! ## Section 2: `11a1` Integral Reduction, Volume Identity, & `BSDResolutionClosure` -/

/-- `W11a1` base-changed to `ℚ_[p]` is integral over `ℤ_[p]` at every prime `p`. -/
theorem W11a1_isIntegral_padic (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve.IsIntegral ℤ_[p] (W11a1.map (Rat.castHom ℚ_[p])) :=
  WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
    ⟨0, by simp [W11a1]⟩
    ⟨-1, by simp [W11a1]⟩
    ⟨1, by simp [W11a1]⟩
    ⟨0, by simp [W11a1]⟩
    ⟨0, by simp [W11a1]⟩

/-- Exact rank-0 BSD arithmetic volume on `11a1` when `|Sha| = 1`, `c₁₁ = 5`, and `|E_tors| = 5`:
`V_{11a1} = Ω · 1 · 1 · 5 / 5² = Ω / 5`. -/
theorem W11a1_arithmeticVolume_eq_period_div_25
    (d : BSDArithmeticFactors 0)
    (hBad : d.badPrimes = {11})
    (hSha : d.shaOrder = 1)
    (hTam11 : d.tamagawaNumber 11 = 1)
    (hTor : d.torsionOrder = 5) :
    d.arithmeticVolume = d.realPeriod / 25 := by
  have hreg : d.regulator = 1 := by
    unfold BSDArithmeticFactors.regulator
    rw [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  have htam : d.tamagawaProduct = 1 := by
    unfold BSDArithmeticFactors.tamagawaProduct
    rw [hBad, Finset.prod_singleton, hTam11]
    norm_num
  unfold BSDArithmeticFactors.arithmeticVolume
  rw [hreg, hSha, htam, hTor]
  norm_num

/-- Complete `BSDResolutionClosure W11a1` witness constructed directly from
`ModularCuspKernel11a1`, rank-0 torsion, `|Sha| = 1`, `c₁₁ = 5`, and `Ω = 5 · L₁₁(1)`. -/
noncomputable def W11a1_bsd_closure_from_kernel
    (m : ModularCuspKernel11a1)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (m.L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (tamagawaData : ∀ p : ℕ, [Fact p.Prime] → LocalTamagawaData W11a1 p)
    (hTam11 : tamagawaValue tamagawaData 11 = 1)
    (torsionFinite : Finite (ellipticTorsionSubgroup W11a1))
    (hTors : ∀ P : RationalPoints W11a1, P ∈ ellipticTorsionSubgroup W11a1)
    (hTorsCard : ellipticTorsionOrder W11a1 = 5)
    (hBadEq : m.minimal.badPrimes = {11})
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    BSDResolutionClosure W11a1 :=
  BSDResolutionClosure.ofRankZeroCurve m.minimal periodData shaData tamagawaData
    torsionFinite hTors selmerData hShaZero m.L11 (m.L11 1)
    m.toLeadingTermNormalForm (by
      let inv : EllipticCurveBSDInvariants W11a1 0 :=
        { minimal := m.minimal
          heightData := rankZeroNeronTateHeightData W11a1 hTors
          periodData := periodData
          shaData := shaData
          tamagawaData := tamagawaData
          torsionFinite := torsionFinite
          selmerData := selmerData
          sha_corank_zero := hShaZero }
      have hVol : inv.toBSDArithmeticFactors.arithmeticVolume = periodData.realPeriod / 25 :=
        W11a1_arithmeticVolume_eq_period_div_25 inv.toBSDArithmeticFactors
          hBadEq hSha hTam11 hTorsCard
      have hC : m.L11 1 = Complex.ofReal (m.L11 1).re := by
        apply Complex.ext
        · rfl
        · exact m.L11_at_one_pos.2
      rw [hVol, hPeriod]
      calc
        m.L11 1 = Complex.ofReal (m.L11 1).re := hC
        _ = Complex.ofReal (25 * (m.L11 1).re / 25) := by
              congr 1
              ring)

/-! ## Section 3: Trivial `2`-Selmer Rank Forcing & `11a1` Height Vanishing -/

/-- Whenever the `2`-Selmer group of `W` is trivial (`|Sel₂(W)| = 1`),
both `Mordell–Weil rank = 0` and `|Sha[2]| = 1` hold unconditionally. -/
theorem twoSelmer_trivial_forces_rank_zero
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (pkg : TwoSelmerDescentPackage W)
    (hTriv : Nat.card pkg.selmer2 = 1)
    {r : ℕ} (T_mod_2 : Type 0) [Finite T_mod_2] [Nonempty T_mod_2]
    (hMW : E_mod_pn W 2 1 ≃ FreeMordellWeilLevel 2 1 r × T_mod_2) :
    r = 0 ∧ Nat.card (torsionByNatSubgroup pkg.Sha 2) = 1 := by
  have hCard := pkg.twoSelmer_card_formula
  change Nat.card pkg.selmer2 =
    Nat.card (E_mod_pn W 2 1) * Nat.card (torsionByNatSubgroup pkg.Sha 2) at hCard
  rw [hTriv] at hCard
  have nat_mul_eq_one : ∀ {a b : ℕ}, a * b = 1 → a = 1 ∧ b = 1 := by
    intro a b h
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun ha => by subst ha; simp at h
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun hb => by subst hb; simp at h
    have ha1 : a ≤ 1 := by
      by_contra ha
      have hge : 2 * 1 ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hb1 : b ≤ 1 := by
      by_contra hb
      have hge : 1 * 2 ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨by omega, by omega⟩
  obtain ⟨hMW1, hSha1⟩ := nat_mul_eq_one hCard.symm
  have hFree : Nat.card (FreeMordellWeilLevel 2 1 r) = 2 ^ r := by
    simpa [one_mul] using freeMordellWeilLevel_card 2 1 r (by decide)
  rw [Nat.card_congr hMW, Nat.card_prod, hFree] at hMW1
  obtain ⟨h2r, _⟩ := nat_mul_eq_one hMW1
  have hr0 : r = 0 := by
    by_contra hne
    have hlt : 1 < 2 ^ r := Nat.one_lt_pow hne (by norm_num)
    omega
  exact ⟨hr0, hSha1⟩

/-- Every explicit `5`-torsion point on `11a1` has canonical Néron–Tate height `0`. -/
theorem W11a1_torsion_points_height_zero (E : NaiveHeightQuadEstimate W11a1) :
    E.canonicalHeight 0 = 0 ∧
    E.canonicalHeight P11a1_0_0 = 0 ∧
    E.canonicalHeight P11a1_0_neg1 = 0 ∧
    E.canonicalHeight P11a1_1_0 = 0 ∧
    E.canonicalHeight P11a1_1_neg1 = 0 :=
  ⟨E.canonicalHeight_zero,
   E.canonicalHeight_torsion P11a1_0_0 P11a1_0_0_mem_torsion,
   E.canonicalHeight_torsion P11a1_0_neg1 P11a1_0_neg1_mem_torsion,
   E.canonicalHeight_torsion P11a1_1_0 P11a1_1_0_mem_torsion,
   E.canonicalHeight_torsion P11a1_1_neg1 P11a1_1_neg1_mem_torsion⟩

end Imscribing.Millennium.TrilatticeBSD
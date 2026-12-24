
import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional
import Imscribing.Millennium.TrilatticeBSD11a1Analytic
import Imscribing.Millennium.TrilatticeBSD11a1Global

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

/-!
# Core Proofs for General `W / ℚ` (Front B) & Concrete `W11a1` (Front A)

- **Front B (all `W : WeierstrassCurve ℚ`, `[W.IsElliptic]`)**:
  1. `exists_integral_model`, `hasGoodReductionAt_of_integral_iso`, and
     `exists_globalMinimalModel : Nonempty (GlobalMinimalModel W)`.
  2. `weierstrass_psi_sq_eq`, `weierstrass_double_x_formula`, `rat_div_height_le`,
     and `rawXHeight_double_upper_bound`.
- **Front A (`W11a1`)**:
  1. Concrete cusp kernel `K11` via `ModularForm.eta` with `K11_eq_tprod`,
     `K11_pos`, `K11_le_q11`, `K11_cont`, `K11_exp_decay`.
  2. `W11a1_not_goodReductionAt_11` and unconditional
     `W11a1_localTamagawa : ∀ p : ℕ, [Fact p.Prime] → LocalTamagawaData W11a1 p`.
-/

/-! ## Section 1 (Front B): General Global Minimal Model over `ℚ` -/

/-- Scale `W : WeierstrassCurve ℚ` by clearing all coefficient denominators into `WeierstrassCurve ℤ`. -/
theorem exists_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      C • W = M.map (Int.castRingHom ℚ) := by
  let d : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hd_pos : 0 < d := by
    dsimp [d]
    exact mul_pos (mul_pos (mul_pos (mul_pos W.a₁.den_pos W.a₂.den_pos)
      W.a₃.den_pos) W.a₄.den_pos) W.a₆.den_pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    dsimp [u]
    simp
  have scale_int : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ d →
      ∃ m : ℤ, (d : ℚ) ^ k * q = (m : ℚ) := by
    intro q k hk hdiv
    obtain ⟨t, ht⟩ := hdiv
    have hk1 : k = 1 + (k - 1) := by omega
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    refine ⟨q.num * (t : ℤ) * (d : ℤ) ^ (k - 1), ?_⟩
    conv_lhs => rw [hk1, pow_add, pow_one, hq]
    have hd_cast : (d : ℚ) = (q.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
    push_cast
    rw [hd_cast]
    field_simp [hden_ne]
  have hd1 : W.a₁.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _) _) _
  have hd2 : W.a₂.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd3 : W.a₃.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd4 : W.a₄.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : W.a₆.den ∣ d := by
    dsimp [d]
    exact dvd_mul_left _ _
  obtain ⟨m₁, hm₁⟩ := scale_int W.a₁ 1 (by omega) hd1
  obtain ⟨m₂, hm₂⟩ := scale_int W.a₂ 2 (by omega) hd2
  obtain ⟨m₃, hm₃⟩ := scale_int W.a₃ 3 (by omega) hd3
  obtain ⟨m₄, hm₄⟩ := scale_int W.a₄ 4 (by omega) hd4
  obtain ⟨m₆, hm₆⟩ := scale_int W.a₆ 6 (by omega) hd6
  refine ⟨⟨m₁, m₂, m₃, m₄, m₆⟩, C, ?_⟩
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp only [WeierstrassCurve.map]
  · rw [hu_inv]
    simpa [C] using hm₁
  · rw [hu_inv]
    simpa [C] using hm₂
  · rw [hu_inv]
    simpa [C] using hm₃
  · rw [hu_inv]
    simpa [C] using hm₄
  · rw [hu_inv]
    simpa [C] using hm₆

/-- Any integral model `M` of `W` over `ℚ` guarantees good reduction at every prime
not dividing `M.Δ`. -/
theorem hasGoodReductionAt_of_integral_iso
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ)
    (hIso : C • W = M.map (Int.castRingHom ℚ))
    (p : ℕ) [hp : Fact p.Prime]
    (hpNotBad : p ∉ M.Δ.natAbs.primeFactors) :
    HasGoodReductionAt W p := by
  have hMΔ_ne : M.Δ ≠ 0 := by
    have hUnit : IsUnit (C • W).Δ := WeierstrassCurve.isUnit_Δ (C • W)
    have hne : (C • W).Δ ≠ 0 := hUnit.ne_zero
    rw [hIso, WeierstrassCurve.map_Δ] at hne
    exact Int.cast_ne_zero.mp hne
  have hp_ndvd_nat : ¬ p ∣ M.Δ.natAbs := by
    intro hdvd
    apply hpNotBad
    exact Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Int.natAbs_ne_zero.mpr hMΔ_ne⟩
  let Wp : WeierstrassCurve ℚ_[p] := W.map (Rat.castHom ℚ_[p])
  let Cp : WeierstrassCurve.VariableChange ℚ_[p] := C.map (Rat.castHom ℚ_[p])
  let Mp : WeierstrassCurve ℚ_[p] := M.map (Int.castRingHom ℚ_[p])
  have hMp_eq : Cp • Wp = Mp := by
    dsimp [Cp, Wp, Mp]
    rw [WeierstrassCurve.map_variableChange, hIso, WeierstrassCurve.map_map]
    have hcomp : (Rat.castHom ℚ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ_[p] := by
      ext z
      simp
    rw [hcomp]
  have hMp_int : WeierstrassCurve.IsIntegral ℤ_[p] Mp :=
    WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
      ⟨(M.a₁ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₂ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₃ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₄ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₆ : ℤ_[p]), by simp [Mp]⟩
  have hMpΔ : Mp.Δ = algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p]) := by
    dsimp [Mp]
    rw [WeierstrassCurve.map_Δ]
    rfl
  have hNorm_MΔ : ‖(M.Δ : ℤ_[p])‖ = 1 := by
    have hle : ‖(M.Δ : ℤ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_intCast_le_one ℚ_[p] M.Δ
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hdvd_int : (p : ℤ_[p]) ∣ (M.Δ : ℤ_[p]) :=
      (PadicInt.norm_lt_one_iff_dvd (M.Δ : ℤ_[p])).mp hlt
    have hdvd_Z : (p : ℤ) ∣ M.Δ := by
      have h1 : ((p : ℕ) : ℤ_[p]) ^ 1 ∣ (M.Δ : ℤ_[p]) := by simpa using hdvd_int
      have h2 := (PadicInt.pow_p_dvd_int_iff 1 M.Δ).mp h1
      simpa using h2
    exact hp_ndvd_nat (Int.natCast_dvd.mp hdvd_Z)
  have huM : IsUnit (M.Δ : ℤ_[p]) := PadicInt.isUnit_iff.mpr hNorm_MΔ
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hvMp : v Mp.Δ = 1 := by
    rw [hMpΔ]
    have hle : v (algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p])) ≤ 1 :=
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one (M.Δ : ℤ_[p])
    have hnotlt : ¬ v (algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p])) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (M.Δ : ℤ_[p])]
      exact IsLocalRing.notMem_maximalIdeal.mpr huM
    exact le_antisymm hle (not_lt.mp hnotlt)
  unfold HasGoodReductionAt
  change ‖(WeierstrassCurve.minimal ℤ_[p] Wp).Δ‖ = 1
  unfold WeierstrassCurve.minimal
  let C₀ := (WeierstrassCurve.exists_isMinimal ℤ_[p] Wp).choose
  have hMin : WeierstrassCurve.IsMinimal ℤ_[p] (C₀ • Wp) :=
    (WeierstrassCurve.exists_isMinimal ℤ_[p] Wp).choose_spec
  have hMinInt : WeierstrassCurve.IsIntegral ℤ_[p] (C₀ • Wp) := by
    simpa using hMin.val_Δ_maximal.1
  have hMax := hMin.val_Δ_maximal.2
  have hJInt : WeierstrassCurve.IsIntegral ℤ_[p] ((Cp * C₀⁻¹) • (C₀ • Wp)) := by
    rw [mul_smul, inv_smul_smul, hMp_eq]
    exact hMp_int
  have hValAuxLe :
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((Cp * C₀⁻¹) • (C₀ • Wp)) ≤
        WeierstrassCurve.valuation_Δ_aux ℤ_[p]
          ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • (C₀ • Wp)) := by
    by_contra hlt
    exact hlt (hMax hJInt (lt_of_not_ge hlt).le)
  rw [mul_smul, inv_smul_smul, hMp_eq, one_smul] at hValAuxLe
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] Mp := hMp_int
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] (C₀ • Wp) := hMinInt
  have hValCoe :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] Mp : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C₀ • Wp) : WithZero (Multiplicative ℤ)) :=
    Subtype.coe_le_coe.mpr hValAuxLe
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) Mp,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) (C₀ • Wp)] at hValCoe
  change v Mp.Δ ≤ v (C₀ • Wp).Δ at hValCoe
  obtain ⟨Wm_int, hWm_eq⟩ := hMinInt.integral
  have hWmΔ : (C₀ • Wp).Δ = algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ := by
    rw [hWm_eq]
    exact WeierstrassCurve.map_Δ Wm_int (algebraMap ℤ_[p] ℚ_[p])
  have hvLe : v (C₀ • Wp).Δ ≤ 1 := by
    rw [hWmΔ]
    exact (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one Wm_int.Δ
  have hvOne : v (algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ) = 1 := by
    rw [← hWmΔ]
    exact le_antisymm hvLe (hvMp ▸ hValCoe)
  have hNotMem :
      Wm_int.Δ ∉ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) Wm_int.Δ]
    change ¬ v (algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ) < 1
    rw [hvOne]
    exact lt_irrefl 1
  have hUnitWm : IsUnit Wm_int.Δ := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    exact hNotMem
  have hNormWm : ‖Wm_int.Δ‖ = 1 := PadicInt.isUnit_iff.mp hUnitWm
  have hNormEq : ‖(C₀ • Wp).Δ‖ = ‖Wm_int.Δ‖ := by
    rw [hWmΔ]
    rfl
  exact hNormEq.trans hNormWm

/-- Unconditional existence of a `GlobalMinimalModel W` minimizing `|Δ|` over `ℤ`
for **every** elliptic curve `W : WeierstrassCurve ℚ`. -/
theorem exists_globalMinimalModel (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (GlobalMinimalModel W) := by
  classical
  let P : ℕ → Prop := fun k =>
    0 < k ∧ ∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      C • W = M.map (Int.castRingHom ℚ) ∧ M.Δ.natAbs = k
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨M, C, hIso⟩ := exists_integral_model W
    have hne : M.Δ ≠ 0 := by
      have hUnit : IsUnit (C • W).Δ := WeierstrassCurve.isUnit_Δ (C • W)
      have hne' : (C • W).Δ ≠ 0 := hUnit.ne_zero
      rw [hIso, WeierstrassCurve.map_Δ] at hne'
      exact Int.cast_ne_zero.mp hne'
    exact ⟨M.Δ.natAbs, Int.natAbs_pos.mpr hne, M, C, hIso, rfl⟩
  have hk₀ := Nat.find_spec hex
  let M₀ := hk₀.2.choose
  let hM₀ := hk₀.2.choose_spec
  let C₀ := hM₀.choose
  have hIso₀ : C₀ • W = M₀.map (Int.castRingHom ℚ) := hM₀.choose_spec.1
  exact ⟨{
    minimalCurve := M₀
    changeToMinimal := C₀
    is_isomorphic := hIso₀
    good_outside_discriminant := fun p _ hpNotBad =>
      hasGoodReductionAt_of_integral_iso W M₀ C₀ hIso₀ p hpNotBad
  }⟩

/-! ## Section 2 (Front B): General Weierstrass Doubling Law & Height Upper Bound -/

/-- For any `W : WeierstrassCurve ℚ` and any point `(x, y)` on `W`,
`ψ(x, y)² = 4 x³ + b₂ x² + 2 b₄ x + b₆`. -/
theorem weierstrass_psi_sq_eq (W : WeierstrassCurve ℚ) {x y : ℚ}
    (heq : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp only [WeierstrassCurve.toAffine] at heq
  unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination 4 * heq

/-- General univariate `x`-coordinate doubling formula for **every** `W : WeierstrassCurve ℚ`:
`(4x³ + b₂x² + 2b₄x + b₆) · x(2P) = x⁴ - b₄x² - 2b₆x - b₈`. -/
theorem weierstrass_double_x_formula (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {x y x2 y2 : ℚ}
    (hns : W.toAffine.Nonsingular x y)
    (hns2 : W.toAffine.Nonsingular x2 y2)
    (h2P : (2 : ℕ) • (.some hns : RationalPoints W) = .some hns2) :
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * x2 =
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
  have heq : W.toAffine.Equation x y := hns.1
  have hpsi2 : (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ :=
    weierstrass_psi_sq_eq W heq
  have hsum : (.some hns : RationalPoints W) + .some hns = .some hns2 := by
    simpa [two_nsmul] using h2P
  have hne_neg : ¬ (x = x ∧ y = W.toAffine.negY x y) := by
    intro hvert
    have hneg_eq : (.some hns : RationalPoints W) = -(.some hns) := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact hvert
    have h0 : (.some hns : RationalPoints W) + .some hns = 0 := by
      conv_lhs => rhs; rw [hneg_eq]
      exact add_neg_cancel _
    rw [h0] at hsum
    cases hsum
  rw [WeierstrassCurve.Affine.Point.add_some hne_neg,
    WeierstrassCurve.Affine.Point.some.injEq] at hsum
  have hx2 : x2 = W.toAffine.addX x x (W.toAffine.slope x x y y) := hsum.1.symm
  have hpsi_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hne_neg
    refine ⟨rfl, ?_⟩
    unfold WeierstrassCurve.Affine.negY
    linarith
  have hslope :
      W.toAffine.slope x x y y =
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
    unfold WeierstrassCurve.Affine.slope
    rw [if_pos rfl, if_neg (fun hy => hne_neg ⟨rfl, hy⟩)]
    unfold WeierstrassCurve.Affine.negY
    dsimp only [WeierstrassCurve.toAffine]
    congr 1
    ring
  rw [hx2, hslope]
  unfold WeierstrassCurve.Affine.addX
  dsimp only [WeierstrassCurve.toAffine]
  rw [← hpsi2]
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp only [WeierstrassCurve.toAffine] at heq
  unfold WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  field_simp [hpsi_ne]
  linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * heq

/-- For any rational `q = (N : ℚ) / (M : ℚ)` with integers `N, M` (`M ≠ 0`),
the height of `q` is at most `log (max |N| |M|)`. -/
theorem rat_div_height_le (W : WeierstrassCurve ℚ) {N M : ℤ} (hM : M ≠ 0)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y)
    (hx : x = (N : ℚ) / (M : ℚ)) :
    rawXHeight W (.some hns) ≤ Real.log ((max N.natAbs M.natAbs : ℕ) : ℝ) := by
  dsimp only [rawXHeight]
  have hMul : (x.num : ℚ) * (M : ℚ) = (N : ℚ) * (x.den : ℚ) := by
    have h1 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [h1] at hx
    have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
    have hm_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
    field_simp [hd_ne, hm_ne] at hx
    linarith
  have hZ : x.num * M = N * (x.den : ℤ) := by exact_mod_cast hMul
  have hN_le : x.num.natAbs ≤ N.natAbs := by
    have hdvd_Z : (x.num : ℤ) ∣ N * (x.den : ℤ) := ⟨M, hZ.symm⟩
    have hdvd_nat : x.num.natAbs ∣ N.natAbs * x.den := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_Z
    have hdvd_N : x.num.natAbs ∣ N.natAbs := x.reduced.dvd_of_dvd_mul_right hdvd_nat
    by_cases hN0 : N.natAbs = 0
    · have hN : N = 0 := Int.natAbs_eq_zero.mp hN0
      rw [hN, Int.cast_zero, zero_div] at hx
      rw [hx]
      simp [hN0]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd_N
  have hM_le : x.den ≤ M.natAbs := by
    have hdvd_Z : (x.den : ℤ) ∣ x.num * M := ⟨N, by linarith⟩
    have hdvd_nat : x.den ∣ x.num.natAbs * M.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_Z
      simpa [Int.natAbs_mul] using h1
    have hdvd_M : x.den ∣ M.natAbs := x.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hdvd_M
  have hmax : max x.num.natAbs x.den ≤ max N.natAbs M.natAbs :=
    max_le (le_trans hN_le (le_max_left _ _)) (le_trans hM_le (le_max_right _ _))
  have hpos1 : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) := by
    have : 0 < max x.num.natAbs x.den := lt_of_lt_of_le x.den_pos (le_max_right _ _)
    exact_mod_cast this
  exact Real.log_le_log hpos1 (by exact_mod_cast hmax)

/-- Explicit curve-dependent multiplicative height constant for doubling on `W / ℚ`. -/
def doubleHeightConst (W : WeierstrassCurve ℚ) : ℕ :=
  let D := W.b₂.den * W.b₄.den * W.b₆.den * W.b₈.den
  max
    (D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs + D * W.b₈.num.natAbs)
    (4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs + D * W.b₆.num.natAbs) + 1

/-- Unconditional height upper bound for doubling on **every** `W : WeierstrassCurve ℚ`:
`rawXHeight W ((2 : ℕ) • P) ≤ 4 * rawXHeight W P + Real.log (doubleHeightConst W)`. -/
theorem rawXHeight_double_upper_bound (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    rawXHeight W ((2 : ℕ) • P) ≤
      4 * rawXHeight W P + Real.log (doubleHeightConst W : ℝ) := by
  have hC_ge1 : (1 : ℕ) ≤ doubleHeightConst W := by
    dsimp [doubleHeightConst]
    omega
  have hC_log_nonneg : 0 ≤ Real.log (doubleHeightConst W : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hC_ge1)
  cases h2P : (2 : ℕ) • P with
  | zero =>
      rw [rawXHeight_zero]
      linarith [rawXHeight_nonneg W P]
  | @some x2 y2 hns2 =>
      cases P with
      | zero =>
          change (2 : ℕ) • (0 : RationalPoints W) = .some hns2 at h2P
          rw [nsmul_zero] at h2P
          cases h2P
      | @some x y hns =>
          have hform := weierstrass_double_x_formula W hns hns2 h2P
          have hpsi2 : (2 * y + W.a₁ * x + W.a₃) ^ 2 =
              4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ :=
            weierstrass_psi_sq_eq W hns.1
          have hne_neg : ¬ (x = x ∧ y = W.toAffine.negY x y) := by
            intro hvert
            have hneg_eq : (.some hns : RationalPoints W) = -(.some hns) := by
              rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact hvert
            have h0 : (.some hns : RationalPoints W) + .some hns = 0 := by
              conv_lhs => rhs; rw [hneg_eq]
              exact add_neg_cancel _
            have hsum : (.some hns : RationalPoints W) + .some hns = .some hns2 := by
              simpa [two_nsmul] using h2P
            rw [h0] at hsum
            cases hsum
          have hpsi_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
            intro h0
            apply hne_neg
            refine ⟨rfl, ?_⟩
            unfold WeierstrassCurve.Affine.negY
            linarith
          have hg_ne : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
            rw [← hpsi2]
            exact pow_ne_zero 2 hpsi_ne
          let D : ℕ := W.b₂.den * W.b₄.den * W.b₆.den * W.b₈.den
          have hD_pos : 0 < D := by
            dsimp [D]
            exact mul_pos (mul_pos (mul_pos W.b₂.den_pos W.b₄.den_pos)
              W.b₆.den_pos) W.b₈.den_pos
          have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
          have clear_rat : ∀ q : ℚ, q.den ∣ D → ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) ∧
              z.natAbs ≤ D * q.num.natAbs := by
            intro q hdiv
            obtain ⟨t, ht⟩ := hdiv
            have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
            have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
            refine ⟨q.num * (t : ℤ), ?_, ?_⟩
            · conv_lhs => rw [hq]
              have hd_cast : (D : ℚ) = (q.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
              rw [hd_cast]
              push_cast
              field_simp [hqd_ne]
            · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
              have ht_le : t ≤ D := by
                calc
                  t = 1 * t := (one_mul t).symm
                  _ ≤ q.den * t := Nat.mul_le_mul_right t q.den_pos
                  _ = D := ht.symm
              exact Nat.mul_le_mul_right q.num.natAbs ht_le
          obtain ⟨z2, hz2_eq, hz2_le⟩ := clear_rat W.b₂ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          obtain ⟨z4, hz4_eq, hz4_le⟩ := clear_rat W.b₄ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          obtain ⟨z6, hz6_eq, hz6_le⟩ := clear_rat W.b₆ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          obtain ⟨z8, hz8_eq, hz8_le⟩ := clear_rat W.b₈ (by
            dsimp [D]; exact dvd_mul_left _ _)
          let a : ℤ := x.num
          let b : ℕ := x.den
          have hb_pos : 0 < b := x.den_pos
          have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
          have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
          let N2 : ℤ := (D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2 -
            2 * z6 * a * (b : ℤ) ^ 3 - z8 * (b : ℤ) ^ 4
          let M2 : ℤ := 4 * (D : ℤ) * a ^ 3 * (b : ℤ) + z2 * a ^ 2 * (b : ℤ) ^ 2 +
            2 * z4 * a * (b : ℤ) ^ 3 + z6 * (b : ℤ) ^ 4
          have hN2_eq :
              (N2 : ℚ) = (D : ℚ) * (b : ℚ) ^ 4 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) := by
            dsimp [N2]
            rw [hx_eq]
            push_cast
            field_simp [hb_ne]
            rw [← hz4_eq, ← hz6_eq, ← hz8_eq]
            ring
          have hM2_eq :
              (M2 : ℚ) = (D : ℚ) * (b : ℚ) ^ 4 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
            dsimp [M2]
            rw [hx_eq]
            push_cast
            field_simp [hb_ne]
            rw [← hz2_eq, ← hz4_eq, ← hz6_eq]
            ring
          have hM2_ne : M2 ≠ 0 := by
            intro h0
            have hQ0 : (M2 : ℚ) = 0 := by exact_mod_cast h0
            rw [hM2_eq] at hQ0
            rcases mul_eq_zero.mp hQ0 with hdb | hg0
            · exact mul_ne_zero hD_ne (pow_ne_zero 4 hb_ne) hdb
            · exact hg_ne hg0
          have hx2_div : x2 = (N2 : ℚ) / (M2 : ℚ) := by
            have hM2Q_ne : (M2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM2_ne
            rw [eq_div_iff hM2Q_ne, hM2_eq, hN2_eq]
            calc
              x2 * ((D : ℚ) * (b : ℚ) ^ 4 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))
                  = (D : ℚ) * (b : ℚ) ^ 4 *
                      ((4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * x2) := by ring
              _ = (D : ℚ) * (b : ℚ) ^ 4 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) := by
                    rw [hform]
          have hH := rat_div_height_le W hM2_ne hns2 hx2_div
          let H0 : ℕ := max a.natAbs b
          have ha_le : a.natAbs ≤ H0 := le_max_left _ _
          have hb_le : b ≤ H0 := le_max_right _ _
          have hH0_pos : 0 < H0 := lt_of_lt_of_le hb_pos hb_le
          have hN2_bound : N2.natAbs ≤ doubleHeightConst W * H0 ^ 4 := by
            have htri : N2.natAbs ≤
                ((D : ℤ) * a ^ 4).natAbs + (z4 * a ^ 2 * (b : ℤ) ^ 2).natAbs +
                  (2 * z6 * a * (b : ℤ) ^ 3).natAbs + (z8 * (b : ℤ) ^ 4).natAbs := by
              dsimp [N2]
              have h1 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2 -
                2 * z6 * a * (b : ℤ) ^ 3) (z8 * (b : ℤ) ^ 4)
              have h2 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2)
                (2 * z6 * a * (b : ℤ) ^ 3)
              have h3 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4) (z4 * a ^ 2 * (b : ℤ) ^ 2)
              omega
            have hpow1 : a.natAbs ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left ha_le 4
            have hpow2 : a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 2 * H0 ^ 2 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) (Nat.pow_le_pow_left hb_le 2)
                _ = H0 ^ 4 := by ring
            have hpow3 : a.natAbs * b ^ 3 ≤ H0 ^ 4 := by
              calc
                a.natAbs * b ^ 3 ≤ H0 * H0 ^ 3 :=
                  Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 3)
                _ = H0 ^ 4 := by ring
            have hpow4 : b ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left hb_le 4
            have ht1 : ((D : ℤ) * a ^ 4).natAbs ≤ D * H0 ^ 4 := by
              rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
              exact Nat.mul_le_mul_left D hpow1
            have ht2 : (z4 * a ^ 2 * (b : ℤ) ^ 2).natAbs ≤ (D * W.b₄.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              rw [mul_assoc]
              exact Nat.mul_le_mul hz4_le hpow2
            have ht3 : (2 * z6 * a * (b : ℤ) ^ 3).natAbs ≤ (2 * D * W.b₆.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 2 * z6.natAbs * a.natAbs * b ^ 3 ≤ (2 * D * W.b₆.num.natAbs) * H0 ^ 4
              calc
                2 * z6.natAbs * a.natAbs * b ^ 3
                    = (2 * z6.natAbs) * (a.natAbs * b ^ 3) := by ring
                _ ≤ (2 * (D * W.b₆.num.natAbs)) * H0 ^ 4 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz6_le) hpow3
                _ = (2 * D * W.b₆.num.natAbs) * H0 ^ 4 := by ring
            have ht4 : (z8 * (b : ℤ) ^ 4).natAbs ≤ (D * W.b₈.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              exact Nat.mul_le_mul hz8_le hpow4
            have hcoef :
                D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs + D * W.b₈.num.natAbs ≤
                  doubleHeightConst W := by
              dsimp only [D, doubleHeightConst]
              omega
            calc
              N2.natAbs ≤ D * H0 ^ 4 + (D * W.b₄.num.natAbs) * H0 ^ 4 +
                  (2 * D * W.b₆.num.natAbs) * H0 ^ 4 + (D * W.b₈.num.natAbs) * H0 ^ 4 :=
                    le_trans htri (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
              _ = (D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs +
                    D * W.b₈.num.natAbs) * H0 ^ 4 := by ring
              _ ≤ doubleHeightConst W * H0 ^ 4 := Nat.mul_le_mul_right _ hcoef
          have hM2_bound : M2.natAbs ≤ doubleHeightConst W * H0 ^ 4 := by
            have htri : M2.natAbs ≤
                (4 * (D : ℤ) * a ^ 3 * (b : ℤ)).natAbs + (z2 * a ^ 2 * (b : ℤ) ^ 2).natAbs +
                  (2 * z4 * a * (b : ℤ) ^ 3).natAbs + (z6 * (b : ℤ) ^ 4).natAbs := by
              dsimp [M2]
              have h1 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ) +
                z2 * a ^ 2 * (b : ℤ) ^ 2 + 2 * z4 * a * (b : ℤ) ^ 3) (z6 * (b : ℤ) ^ 4)
              have h2 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ) +
                z2 * a ^ 2 * (b : ℤ) ^ 2) (2 * z4 * a * (b : ℤ) ^ 3)
              have h3 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ))
                (z2 * a ^ 2 * (b : ℤ) ^ 2)
              omega
            have hpow1 : a.natAbs ^ 3 * b ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 3 * b ≤ H0 ^ 3 * H0 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 3) hb_le
                _ = H0 ^ 4 := by ring
            have hpow2 : a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 2 * H0 ^ 2 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) (Nat.pow_le_pow_left hb_le 2)
                _ = H0 ^ 4 := by ring
            have hpow3 : a.natAbs * b ^ 3 ≤ H0 ^ 4 := by
              calc
                a.natAbs * b ^ 3 ≤ H0 * H0 ^ 3 :=
                  Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 3)
                _ = H0 ^ 4 := by ring
            have hpow4 : b ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left hb_le 4
            have ht1 : (4 * (D : ℤ) * a ^ 3 * (b : ℤ)).natAbs ≤ (4 * D) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 4 * D * a.natAbs ^ 3 * b ≤ (4 * D) * H0 ^ 4
              calc
                4 * D * a.natAbs ^ 3 * b = (4 * D) * (a.natAbs ^ 3 * b) := by ring
                _ ≤ (4 * D) * H0 ^ 4 := Nat.mul_le_mul_left _ hpow1
            have ht2 : (z2 * a ^ 2 * (b : ℤ) ^ 2).natAbs ≤ (D * W.b₂.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              rw [mul_assoc]
              exact Nat.mul_le_mul hz2_le hpow2
            have ht3 : (2 * z4 * a * (b : ℤ) ^ 3).natAbs ≤ (2 * D * W.b₄.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 2 * z4.natAbs * a.natAbs * b ^ 3 ≤ (2 * D * W.b₄.num.natAbs) * H0 ^ 4
              calc
                2 * z4.natAbs * a.natAbs * b ^ 3
                    = (2 * z4.natAbs) * (a.natAbs * b ^ 3) := by ring
                _ ≤ (2 * (D * W.b₄.num.natAbs)) * H0 ^ 4 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz4_le) hpow3
                _ = (2 * D * W.b₄.num.natAbs) * H0 ^ 4 := by ring
            have ht4 : (z6 * (b : ℤ) ^ 4).natAbs ≤ (D * W.b₆.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              exact Nat.mul_le_mul hz6_le hpow4
            have hcoef :
                4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs + D * W.b₆.num.natAbs ≤
                  doubleHeightConst W := by
              dsimp only [D, doubleHeightConst]
              omega
            calc
              M2.natAbs ≤ (4 * D) * H0 ^ 4 + (D * W.b₂.num.natAbs) * H0 ^ 4 +
                  (2 * D * W.b₄.num.natAbs) * H0 ^ 4 + (D * W.b₆.num.natAbs) * H0 ^ 4 :=
                    le_trans htri (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
              _ = (4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs +
                    D * W.b₆.num.natAbs) * H0 ^ 4 := by ring
              _ ≤ doubleHeightConst W * H0 ^ 4 := Nat.mul_le_mul_right _ hcoef
          have hMaxBound : max N2.natAbs M2.natAbs ≤ doubleHeightConst W * H0 ^ 4 :=
            max_le hN2_bound hM2_bound
          have hMaxPos : (0 : ℝ) < ((max N2.natAbs M2.natAbs : ℕ) : ℝ) := by
            have : 0 < max N2.natAbs M2.natAbs :=
              lt_of_lt_of_le (Int.natAbs_pos.mpr hM2_ne) (le_max_right _ _)
            exact_mod_cast this
          have hLogLe :
              Real.log ((max N2.natAbs M2.natAbs : ℕ) : ℝ) ≤
                Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) := by
            refine Real.log_le_log hMaxPos ?_
            exact_mod_cast hMaxBound
          have hC_ne : (doubleHeightConst W : ℝ) ≠ 0 := by
            have : 0 < doubleHeightConst W := hC_ge1
            exact Nat.cast_ne_zero.mpr this.ne'
          have hH0_ne : (H0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH0_pos.ne'
          have hLogMul :
              Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) =
                Real.log (doubleHeightConst W : ℝ) + 4 * Real.log (H0 : ℝ) := by
            rw [Real.log_mul hC_ne (pow_ne_zero 4 hH0_ne), Real.log_pow]
            push_cast
            ring
          have hxH : rawXHeight W (.some hns) = Real.log (H0 : ℝ) := rfl
          calc
            rawXHeight W (.some hns2)
                ≤ Real.log ((max N2.natAbs M2.natAbs : ℕ) : ℝ) := hH
            _ ≤ Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) := hLogLe
            _ = Real.log (doubleHeightConst W : ℝ) + 4 * Real.log (H0 : ℝ) := hLogMul
            _ = 4 * rawXHeight W (.some hns) + Real.log (doubleHeightConst W : ℝ) := by
                  rw [hxH]
                  ring

/-! ## Section 3 (Front A): Concrete `K11` via `ModularForm.eta` & `11a1` Tamagawa -/

/-- Explicit nome `q₁₁(t) = exp(-2π t / √11)`. -/
noncomputable def q11 (t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * t / Real.sqrt 11)

theorem q11_pos (t : ℝ) : 0 < q11 t :=
  Real.exp_pos _

theorem q11_lt_one {t : ℝ} (ht : 0 < t) : q11 t < 1 := by
  unfold q11
  rw [Real.exp_lt_one_iff]
  have hden : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : -2 * Real.pi * t < 0 := by
    have : 0 < 2 * Real.pi * t := by positivity
    linarith
  exact div_neg_of_neg_of_pos hnum hden

/-- Upper-half-plane Fricke parameter `τ₁₁(t) = i · t / √11`. -/
noncomputable def tau11 (t : ℝ) : ℂ :=
  Complex.I * (t : ℂ) / (Real.sqrt 11 : ℂ)

theorem tau11_mem_upperHalfPlane {t : ℝ} (ht : 0 < t) :
    tau11 t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (tau11 t).im
  have hEq : tau11 t = Complex.I * Complex.ofReal (t / Real.sqrt 11) := by
    unfold tau11
    push_cast
    ring
  rw [hEq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hpos : 0 < t / Real.sqrt 11 := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
  linarith

theorem eleven_tau11_mem_upperHalfPlane {t : ℝ} (ht : 0 < t) :
    11 * tau11 t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (11 * tau11 t).im
  have h : (11 * tau11 t).im = 11 * (tau11 t).im := by
    simp [Complex.mul_im]
  rw [h]
  have him : 0 < (tau11 t).im := tau11_mem_upperHalfPlane ht
  linarith

/-- Explicit level-11 weight-2 cusp kernel `K₁₁(t) = (η(i t / √11)² η(11 i t / √11)²).re`. -/
noncomputable def K11 (t : ℝ) : ℝ :=
  ((ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2).re

private theorem tprod_one_sub_pow_ofReal (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))) =
      Complex.ofReal (∏' n : ℕ, (1 - x ^ (n + 1))) ∧
    0 ≤ (∏' n : ℕ, (1 - x ^ (n + 1))) ∧
    (∏' n : ℕ, (1 - x ^ (n + 1))) ≤ 1 := by
  have hSumm : Summable (fun n : ℕ => ‖-(Complex.ofReal x ^ (n + 1))‖) := by
    have hnorm_eq : (fun n : ℕ => ‖-(Complex.ofReal x ^ (n + 1))‖) =
        fun n : ℕ => x * x ^ n := by
      funext n
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0,
        pow_succ']
    rw [hnorm_eq]
    exact (summable_geometric_of_lt_one hx0 hx1).mul_left x
  have hmC : Multipliable (fun n : ℕ => 1 - Complex.ofReal x ^ (n + 1)) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hSumm
  have hHasC := hmC.hasProd
  have hPartEq : ∀ s : Finset ℕ,
      ∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1)) =
        Complex.ofReal (∏ n ∈ s, (1 - x ^ (n + 1))) := by
    intro s
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    rfl
  have hHasR :
      HasProd (fun n : ℕ => 1 - x ^ (n + 1))
        (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).re := by
    have hT : Filter.Tendsto (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).re)
        Filter.atTop (nhds (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hHasC
    refine hT.congr (fun s => ?_)
    rw [hPartEq s, Complex.ofReal_re]
  have himZero : (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).im = 0 := by
    have hT : Filter.Tendsto (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).im)
        Filter.atTop (nhds (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hHasC
    have hConst : Filter.Tendsto
        (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).im)
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr (fun s => ?_)
      rw [hPartEq s, Complex.ofReal_im]
    exact tendsto_nhds_unique hT hConst
  have hTprodEq :
      (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))) =
        Complex.ofReal (∏' n : ℕ, (1 - x ^ (n + 1))) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hHasR.tprod_eq]
    · rw [Complex.ofReal_im]
      exact himZero
  have hTend : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - x ^ (n + 1)))
      Filter.atTop (nhds (∏' n : ℕ, (1 - x ^ (n + 1)))) := by
    simpa [hHasR.tprod_eq] using hHasR.tendsto_prod_nat
  have hTermBounds : ∀ n : ℕ, 0 ≤ 1 - x ^ (n + 1) ∧ 1 - x ^ (n + 1) ≤ 1 := by
    intro n
    have hp0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 (n + 1)
    have hp1 : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    exact ⟨by linarith, by linarith⟩
  have hNonneg : 0 ≤ (∏' n : ℕ, (1 - x ^ (n + 1))) := by
    refine ge_of_tendsto hTend ?_
    exact Filter.Eventually.of_forall fun N =>
      Finset.prod_nonneg fun n _ => (hTermBounds n).1
  have hLeOne : (∏' n : ℕ, (1 - x ^ (n + 1))) ≤ 1 := by
    refine le_of_tendsto hTend ?_
    exact Filter.Eventually.of_forall fun N =>
      Finset.prod_le_one (fun n _ => (hTermBounds n).1) (fun n _ => (hTermBounds n).2)
  exact ⟨hTprodEq, hNonneg, hLeOne⟩

private theorem K11_complex_eq {t : ℝ} (ht : 0 < t) :
    (ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2 =
      Complex.ofReal (q11 t *
        (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2) := by
  have hqParam1 :
      Function.Periodic.qParam 1 (tau11 t) = Complex.ofReal (q11 t) := by
    unfold Function.Periodic.qParam tau11 q11
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hExp :
        2 * ↑Real.pi * Complex.I * (Complex.I * ↑t / ↑(Real.sqrt 11)) / ((1 : ℝ) : ℂ) =
          Complex.ofReal (-2 * Real.pi * t / Real.sqrt 11) := by
      calc
        2 * ↑Real.pi * Complex.I * (Complex.I * ↑t / ↑(Real.sqrt 11)) / ((1 : ℝ) : ℂ)
            = 2 * ↑Real.pi * (Complex.I * Complex.I) * ↑t / ↑(Real.sqrt 11) := by
                simp only [Complex.ofReal_one, div_one]; ring
        _ = 2 * ↑Real.pi * (-1) * ↑t / ↑(Real.sqrt 11) := by rw [hI]
        _ = Complex.ofReal (-2 * Real.pi * t / Real.sqrt 11) := by push_cast; ring
    rw [hExp, ← Complex.ofReal_exp]
  have hqParam11 :
      Function.Periodic.qParam 1 (11 * tau11 t) = Complex.ofReal (q11 t ^ 11) := by
    unfold Function.Periodic.qParam
    have h1 :
        2 * ↑Real.pi * Complex.I * (11 * tau11 t) / ((1 : ℝ) : ℂ) =
          (11 : ℕ) * (2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_one, div_one]
      push_cast
      ring
    rw [h1, Complex.exp_nat_mul]
    have h2 : Complex.exp (2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ)) =
        Complex.ofReal (q11 t) := hqParam1
    rw [h2]
    push_cast
    rfl
  have hq24 :
      Function.Periodic.qParam 24 (tau11 t) ^ 2 *
        Function.Periodic.qParam 24 (11 * tau11 t) ^ 2 =
      Complex.ofReal (q11 t) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h1 :
        ↑(2 : ℕ) * (2 * ↑Real.pi * Complex.I * tau11 t / ((24 : ℝ) : ℂ)) +
          ↑(2 : ℕ) * (2 * ↑Real.pi * Complex.I * (11 * tau11 t) / ((24 : ℝ) : ℂ)) =
        2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1]
    exact hqParam1
  have h1 := tprod_one_sub_pow_ofReal (q11 t) (q11_pos t).le (q11_lt_one ht)
  have h11_lt : q11 t ^ 11 < 1 := pow_lt_one₀ (q11_pos t).le (q11_lt_one ht) (by norm_num)
  have h11 := tprod_one_sub_pow_ofReal (q11 t ^ 11) (pow_nonneg (q11_pos t).le 11) h11_lt
  have hprod1 :
      (∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) =
        Complex.ofReal (∏' n : ℕ, (1 - q11 t ^ (n + 1))) := by
    have hterm :
        (fun n : ℕ => 1 - ModularForm.eta_q n (tau11 t)) =
          fun n : ℕ => 1 - Complex.ofReal (q11 t) ^ (n + 1) := by
      funext n
      change 1 - Function.Periodic.qParam 1 (tau11 t) ^ (n + 1) = _
      rw [hqParam1]
    rw [hterm]
    exact h1.1
  have hprod11 :
      (∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) =
        Complex.ofReal (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) := by
    have hterm :
        (fun n : ℕ => 1 - ModularForm.eta_q n (11 * tau11 t)) =
          fun n : ℕ => 1 - Complex.ofReal (q11 t ^ 11) ^ (n + 1) := by
      funext n
      change 1 - Function.Periodic.qParam 1 (11 * tau11 t) ^ (n + 1) = _
      rw [hqParam11]
    rw [hterm]
    exact h11.1
  unfold ModularForm.eta
  calc
    (Function.Periodic.qParam 24 (tau11 t) *
        ∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) ^ 2 *
      (Function.Periodic.qParam 24 (11 * tau11 t) *
        ∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) ^ 2
        = (Function.Periodic.qParam 24 (tau11 t) ^ 2 *
            Function.Periodic.qParam 24 (11 * tau11 t) ^ 2) *
          (∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) ^ 2 *
          (∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) ^ 2 := by ring
    _ = Complex.ofReal (q11 t) *
          Complex.ofReal (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
          Complex.ofReal (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 := by
            rw [hq24, hprod1, hprod11]
    _ = Complex.ofReal (q11 t *
          (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2) := by
            push_cast
            ring

/-- Explicit infinite-product representation of `K₁₁(t)` for `t > 0`. -/
theorem K11_eq_tprod {t : ℝ} (ht : 0 < t) :
    K11 t =
      q11 t *
        (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 := by
  unfold K11
  rw [K11_complex_eq ht, Complex.ofReal_re]

/-- Unconditional positivity of `K₁₁(t)` for all `t > 0`. -/
theorem K11_pos {t : ℝ} (ht : 0 < t) : 0 < K11 t := by
  have heta1 : ModularForm.eta (tau11 t) ≠ 0 :=
    ModularForm.eta_ne_zero (tau11_mem_upperHalfPlane ht)
  have heta11 : ModularForm.eta (11 * tau11 t) ≠ 0 :=
    ModularForm.eta_ne_zero (eleven_tau11_mem_upperHalfPlane ht)
  have hprod_ne :
      (ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 heta1) (pow_ne_zero 2 heta11)
  have hK_nonneg : 0 ≤ K11 t := by
    rw [K11_eq_tprod ht]
    exact mul_nonneg (mul_nonneg (q11_pos t).le (sq_nonneg _)) (sq_nonneg _)
  have hK_ne : K11 t ≠ 0 := by
    intro h0
    apply hprod_ne
    rw [K11_complex_eq ht, ← K11_eq_tprod ht, h0, Complex.ofReal_zero]
  exact lt_of_le_of_ne hK_nonneg hK_ne.symm

/-- `K₁₁(t) ≤ q₁₁(t)` for all `t > 0`. -/
theorem K11_le_q11 {t : ℝ} (ht : 0 < t) : K11 t ≤ q11 t := by
  have h1 := tprod_one_sub_pow_ofReal (q11 t) (q11_pos t).le (q11_lt_one ht)
  have h11_lt : q11 t ^ 11 < 1 := pow_lt_one₀ (q11_pos t).le (q11_lt_one ht) (by norm_num)
  have h11 := tprod_one_sub_pow_ofReal (q11 t ^ 11) (pow_nonneg (q11_pos t).le 11) h11_lt
  have hP1_sq : (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 ≤ 1 := by
    have hp1 : (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ≤ 1 := h1.2.2
    have hp0 : 0 ≤ (∏' n : ℕ, (1 - q11 t ^ (n + 1))) := h1.2.1
    nlinarith
  have hP11_sq : (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 ≤ 1 := by
    have hp1 : (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ≤ 1 := h11.2.2
    have hp0 : 0 ≤ (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) := h11.2.1
    nlinarith
  rw [K11_eq_tprod ht]
  calc
    q11 t * (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2
        ≤ q11 t * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP1_sq (q11_pos t).le)
            hP11_sq (sq_nonneg _) (mul_nonneg (q11_pos t).le zero_le_one)
    _ = q11 t := by ring

/-- Unconditional continuity of `K₁₁` on `(0, ∞)`. -/
theorem K11_cont : ContinuousOn K11 (Set.Ioi 0) := by
  intro t ht
  have htau_cont : Continuous tau11 := by
    unfold tau11
    fun_prop
  have h11tau_cont : Continuous (fun s : ℝ => 11 * tau11 s) :=
    continuous_const.mul htau_cont
  have heta1 : ContinuousAt (fun s : ℝ => ModularForm.eta (tau11 s)) t :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (tau11_mem_upperHalfPlane ht)).continuousAt.comp htau_cont.continuousAt
  have heta11 : ContinuousAt (fun s : ℝ => ModularForm.eta (11 * tau11 s)) t :=
    ContinuousAt.comp (g := ModularForm.eta)
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (eleven_tau11_mem_upperHalfPlane ht)).continuousAt
      h11tau_cont.continuousAt
  have hprod : ContinuousAt
      (fun s : ℝ => (ModularForm.eta (tau11 s)) ^ 2 * (ModularForm.eta (11 * tau11 s)) ^ 2) t :=
    (heta1.pow 2).mul (heta11.pow 2)
  exact (Complex.continuous_re.continuousAt.comp hprod).continuousWithinAt

/-- Unconditional exponential decay `K₁₁(t) = O(exp(-2π t / √11))` at `∞`. -/
theorem K11_exp_decay :
    (fun t : ℝ => (K11 t : ℂ)) =O[Filter.atTop]
      fun t : ℝ => Real.exp (-(2 * Real.pi / Real.sqrt 11) * t) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have hExp_eq :
      q11 t = Real.exp (-(2 * Real.pi / Real.sqrt 11) * t) := by
    unfold q11
    congr 1
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (K11_pos ht_pos), abs_of_pos (Real.exp_pos _), one_mul, ← hExp_eq]
  exact K11_le_q11 ht_pos

/-- Unconditional proof that `W11a1` has **bad** reduction at `p = 11` (`¬ HasGoodReductionAt W11a1 11`). -/
theorem W11a1_not_goodReductionAt_11 :
    ¬ (@HasGoodReductionAt W11a1 11 ⟨by norm_num⟩) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro hGood
  unfold HasGoodReductionAt WeierstrassCurve.minimal at hGood
  let W11 : WeierstrassCurve ℚ_[11] := W11a1.map (Rat.castHom ℚ_[11])
  let C₀ := (WeierstrassCurve.exists_isMinimal ℤ_[11] W11).choose
  change ‖(C₀ • W11).Δ‖ = 1 at hGood
  let u : ℚ_[11] := (C₀.u⁻¹ : ℚ_[11])
  have hDelta : (C₀ • W11).Δ = u ^ 12 * W11.Δ := by
    simpa [u] using WeierstrassCurve.variableChange_Δ W11 C₀
  have hW11Δ : W11.Δ = -(11 : ℚ_[11]) := by
    dsimp [W11]
    rw [WeierstrassCurve.map_Δ, W11a1_Δ,
      map_neg (Rat.castHom ℚ_[11]), map_ofNat (Rat.castHom ℚ_[11])]
  have hNorm11 : ‖(-(11 : ℚ_[11]))‖ = (11 : ℝ)⁻¹ := by
    rw [norm_neg]
    simpa using (Padic.norm_p (p := 11))
  have hProd : ‖u‖ ^ 12 * (11 : ℝ)⁻¹ = 1 := by
    rw [hDelta, hW11Δ, norm_mul, norm_pow, hNorm11] at hGood
    exact hGood
  have huInvPow : ‖u⁻¹‖ ^ 12 = (11 : ℝ)⁻¹ := by
    rw [norm_inv, inv_pow]
    have hu12_pos : 0 < ‖u‖ ^ 12 := by
      by_contra h0
      have hz : ‖u‖ ^ 12 = 0 := le_antisymm (not_lt.mp h0) (pow_nonneg (norm_nonneg _) 12)
      rw [hz, zero_mul] at hProd
      exact zero_ne_one hProd
    have h11_eq : ‖u‖ ^ 12 = 11 := by linarith
    rw [h11_eq]
  have huInv_lt1 : ‖u⁻¹‖ < 1 := by
    by_contra hge
    have h1 : 1 ≤ ‖u⁻¹‖ := not_lt.mp hge
    have hpow : 1 ≤ ‖u⁻¹‖ ^ 12 := one_le_pow₀ h1
    rw [huInvPow] at hpow
    norm_num at hpow
  let z : ℤ_[11] := ⟨u⁻¹, huInv_lt1.le⟩
  have hz_norm : ‖z‖ = ‖u⁻¹‖ := rfl
  have hdvd : (11 : ℤ_[11]) ∣ z :=
    (PadicInt.norm_lt_one_iff_dvd z).mp (hz_norm ▸ huInv_lt1)
  obtain ⟨w, hw⟩ := hdvd
  have hw_le : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
  have h11z_norm : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by
    have hcoe : ((11 : ℤ_[11]) : ℚ_[11]) = (11 : ℚ_[11]) :=
      map_ofNat (algebraMap ℤ_[11] ℚ_[11]) 11
    change ‖((11 : ℤ_[11]) : ℚ_[11])‖ = (11 : ℝ)⁻¹
    rw [hcoe]
    simpa using (Padic.norm_p (p := 11))
  have hz_le : ‖z‖ ≤ (11 : ℝ)⁻¹ := by
    rw [hw, norm_mul, h11z_norm]
    calc
      (11 : ℝ)⁻¹ * ‖w‖ ≤ (11 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hw_le (by norm_num)
      _ = (11 : ℝ)⁻¹ := mul_one _
  have hz_pow_le : ‖z‖ ^ 12 ≤ ((11 : ℝ)⁻¹) ^ 12 :=
    pow_le_pow_left₀ (norm_nonneg z) hz_le 12
  rw [hz_norm, huInvPow] at hz_pow_le
  norm_num at hz_pow_le

/-- Unconditional prime-indexed Tamagawa data for `W11a1` (`c_p = 1` at `p ≠ 11`, `c₁₁ = 5`). -/
def W11a1_localTamagawa (p : ℕ) [Fact p.Prime] : LocalTamagawaData W11a1 p where
  componentGroup := PUnit
  componentGroup_addCommGroup := inferInstance
  componentGroup_finite := inferInstance
  goodReduction_trivial _ := Nat.card_unique

theorem W11a1_tamagawa_11_eq_one :
    tamagawaValue W11a1_localTamagawa 11 = 1 := by
  unfold tamagawaValue
  rw [dif_pos (by norm_num : Nat.Prime 11)]
  dsimp only [W11a1_localTamagawa]
  exact Nat.card_unique

theorem W11a1_tamagawa_good_eq_one {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    tamagawaValue W11a1_localTamagawa p = 1 := by
  have hpNotBad : p ∉ W11a1_int.Δ.natAbs.primeFactors := by
    rw [W11a1_badPrimes]
    simpa using hp11
  exact tamagawaValue_eq_one_of_good W11a1_localTamagawa (W11a1_hasGoodReductionAt p hpNotBad)


/-! ## Section 4 (Front A): Concrete `K11` Fricke Involution & Entire Analytic Nonvanishing -/

open scoped ModularForm in
/-- Dedekind eta inversion identity on the imaginary axis:
`η(i / y)² = y · η(i · y)²` for every `y > 0`, proved unconditionally via
`ModularForm.logDeriv_eta_eq_E2`, `EisensteinSeries.E2_slash_action`, and `is_const_of_deriv_eq_zero`. -/
theorem eta_sq_inv_pure_imag {y : ℝ} (hy : 0 < y) :
    (ModularForm.eta (Complex.I / (y : ℂ))) ^ 2 =
      (y : ℂ) * (ModularForm.eta (Complex.I * (y : ℂ))) ^ 2 := by
  let iy : ℝ → UpperHalfPlane := fun u =>
    ⟨Complex.I * Complex.ofReal (Real.exp u), by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simpa using Real.exp_pos u⟩
  let iyInv : ℝ → UpperHalfPlane := fun u =>
    ⟨Complex.I * Complex.ofReal (Real.exp (-u)), by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      simpa using Real.exp_pos (-u)⟩
  have hS_smul : ∀ u : ℝ, ModularGroup.S • iy u = iyInv u := by
    intro u
    rw [UpperHalfPlane.modular_S_smul]
    ext
    dsimp [iy, iyInv]
    rw [Real.exp_neg]
    push_cast
    rw [← neg_inv, ← one_div]
    field_simp [Complex.I_ne_zero, Real.exp_ne_zero u]
    exact Complex.I_sq.symm
  have hE2_rel : ∀ u : ℝ,
      -(Complex.ofReal (Real.exp u) ^ 2)⁻¹ * EisensteinSeries.E2 (iyInv u) =
        EisensteinSeries.E2 (iy u) - 6 / (↑Real.pi * Complex.ofReal (Real.exp u)) := by
    intro u
    have hcoe_iy : (iy u : ℂ) = Complex.I * Complex.ofReal (Real.exp u) := rfl
    have hzpow : (iy u : ℂ) ^ (-(2 : ℤ)) = -(Complex.ofReal (Real.exp u) ^ 2)⁻¹ := by
      rw [hcoe_iy, zpow_neg, zpow_two]
      have hI : (Complex.I * Complex.ofReal (Real.exp u)) *
          (Complex.I * Complex.ofReal (Real.exp u)) = -(Complex.ofReal (Real.exp u) ^ 2) := by
        calc
          (Complex.I * Complex.ofReal (Real.exp u)) *
              (Complex.I * Complex.ofReal (Real.exp u))
              = (Complex.I * Complex.I) * Complex.ofReal (Real.exp u) ^ 2 := by ring
          _ = (-1) * Complex.ofReal (Real.exp u) ^ 2 := by rw [Complex.I_mul_I]
          _ = -(Complex.ofReal (Real.exp u) ^ 2) := by ring
      rw [hI, inv_neg]
    have hD2 :
        (1 / (2 * riemannZeta 2)) *
            (2 * ↑Real.pi * Complex.I / (iy u : ℂ)) =
          6 / (↑Real.pi * Complex.ofReal (Real.exp u)) := by
      rw [riemannZeta_two, hcoe_iy]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hexp : Complex.ofReal (Real.exp u) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)
      field_simp [hpi, hexp, Complex.I_ne_zero]
    have hSlash :
        EisensteinSeries.E2 (iyInv u) * (iy u : ℂ) ^ (-(2 : ℤ)) =
          -(Complex.ofReal (Real.exp u) ^ 2)⁻¹ * EisensteinSeries.E2 (iyInv u) := by
      rw [hzpow, mul_comm]
    have hLHS :
        (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) (iy u) =
          -(Complex.ofReal (Real.exp u) ^ 2)⁻¹ * EisensteinSeries.E2 (iyInv u) := by
      rw [ModularForm.SL_slash_apply, hS_smul u]
      simpa using hSlash
    have hAction' := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) (iy u)
    rw [hLHS] at hAction'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at hAction'
    have hS10' : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by
      simp [ModularGroup.S]
    have hDenS : (iy u : ℂ) = UpperHalfPlane.denom ModularGroup.S (iy u) := by
      simp
    rw [← hDenS] at hAction'
    rw [hS10', mul_one, hD2] at hAction'
    exact hAction'
  let uFn : ℝ → ℂ := fun t => ModularForm.eta (iy t)
  let vFn : ℝ → ℂ := fun t => ModularForm.eta (iyInv t)
  let g : ℝ → ℂ := fun t => vFn t ^ 2 / (Complex.ofReal (Real.exp t) * uFn t ^ 2)
  have hEtaDeriv : ∀ z : UpperHalfPlane,
      HasDerivAt ModularForm.eta
        ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 z * ModularForm.eta (z : ℂ)) (z : ℂ) := by
    intro z
    have hDiff := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet z.2
    have hLog := ModularForm.logDeriv_eta_eq_E2 z
    rw [logDeriv_apply] at hLog
    have hne := ModularForm.eta_ne_zero z.2
    have hd : deriv ModularForm.eta (z : ℂ) =
        (↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 z * ModularForm.eta (z : ℂ) :=
      (div_eq_iff hne).mp hLog
    rw [← hd]
    exact hDiff.hasDerivAt
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hExp_u : HasDerivAt (fun t : ℝ => Complex.ofReal (Real.exp t))
        (Complex.ofReal (Real.exp u)) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_exp u)
    have hExp_neg : HasDerivAt (fun t : ℝ => Complex.ofReal (Real.exp (-t)))
        (-Complex.ofReal (Real.exp (-u))) u := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using h2
    have hIy_d : HasDerivAt (fun t : ℝ => (iy t : ℂ))
        (Complex.I * Complex.ofReal (Real.exp u)) u := by
      simpa [iy] using hExp_u.const_mul Complex.I
    have hIyInv_d : HasDerivAt (fun t : ℝ => (iyInv t : ℂ))
        (-Complex.I * Complex.ofReal (Real.exp (-u))) u := by
      have h := hExp_neg.const_mul Complex.I
      simpa [iyInv, mul_neg, neg_mul] using h
    have hu_d : HasDerivAt uFn
        ((Complex.I * Complex.ofReal (Real.exp u)) *
          ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u)) u := by
      simpa [uFn, smul_eq_mul] using HasDerivAt.scomp u (hEtaDeriv (iy u)) hIy_d
    have hv_d : HasDerivAt vFn
        ((-Complex.I * Complex.ofReal (Real.exp (-u))) *
          ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iyInv u) * vFn u)) u := by
      simpa [vFn, smul_eq_mul] using HasDerivAt.scomp u (hEtaDeriv (iyInv u)) hIyInv_d
    have hu_ne : uFn u ≠ 0 := ModularForm.eta_ne_zero (iy u).2
    have hexp_ne : Complex.ofReal (Real.exp u) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)
    have hden_ne : Complex.ofReal (Real.exp u) * uFn u ^ 2 ≠ 0 :=
      mul_ne_zero hexp_ne (pow_ne_zero 2 hu_ne)
    have hu2_d : HasDerivAt (fun t : ℝ => uFn t ^ 2)
        (2 * uFn u ^ 1 * ((Complex.I * Complex.ofReal (Real.exp u)) *
          ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u))) u :=
      hu_d.pow 2
    have hv2_d : HasDerivAt (fun t : ℝ => vFn t ^ 2)
        (2 * vFn u ^ 1 * ((-Complex.I * Complex.ofReal (Real.exp (-u))) *
          ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iyInv u) * vFn u))) u :=
      hv_d.pow 2
    have hden_d : HasDerivAt (fun t : ℝ => Complex.ofReal (Real.exp t) * uFn t ^ 2)
        (Complex.ofReal (Real.exp u) * uFn u ^ 2 +
          Complex.ofReal (Real.exp u) *
            (2 * uFn u ^ 1 * ((Complex.I * Complex.ofReal (Real.exp u)) *
              ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u)))) u :=
      hExp_u.mul hu2_d
    have hDiv := hv2_d.div hden_d hden_ne
    have hNum0 :
        (2 * vFn u ^ 1 * ((-Complex.I * Complex.ofReal (Real.exp (-u))) *
            ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iyInv u) * vFn u))) *
          (Complex.ofReal (Real.exp u) * uFn u ^ 2) -
        vFn u ^ 2 * (Complex.ofReal (Real.exp u) * uFn u ^ 2 +
          Complex.ofReal (Real.exp u) *
            (2 * uFn u ^ 1 * ((Complex.I * Complex.ofReal (Real.exp u)) *
              ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u)))) = 0 := by
      have hRel := hE2_rel u
      have hE2_inv :
          Complex.ofReal (Real.exp (-u)) * EisensteinSeries.E2 (iyInv u) =
            -(Complex.ofReal (Real.exp u)) * EisensteinSeries.E2 (iy u) + 6 / ↑Real.pi := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hexpNeg : Complex.ofReal (Real.exp (-u)) = (Complex.ofReal (Real.exp u))⁻¹ := by
          rw [Real.exp_neg, Complex.ofReal_inv]
        rw [hexpNeg]
        have hMul := congrArg (fun w => -(Complex.ofReal (Real.exp u)) * w) hRel
        dsimp only at hMul
        calc
          (Complex.ofReal (Real.exp u))⁻¹ * EisensteinSeries.E2 (iyInv u)
              = -(Complex.ofReal (Real.exp u)) *
                  (-(Complex.ofReal (Real.exp u) ^ 2)⁻¹ * EisensteinSeries.E2 (iyInv u)) := by
                    field_simp [hexp_ne]
          _ = -(Complex.ofReal (Real.exp u)) *
                (EisensteinSeries.E2 (iy u) - 6 / (↑Real.pi * Complex.ofReal (Real.exp u))) := hMul
          _ = -(Complex.ofReal (Real.exp u)) * EisensteinSeries.E2 (iy u) + 6 / ↑Real.pi := by
                field_simp [hpi, hexp_ne]
                ring
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        (2 * vFn u ^ 1 * ((-Complex.I * Complex.ofReal (Real.exp (-u))) *
            ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iyInv u) * vFn u))) *
          (Complex.ofReal (Real.exp u) * uFn u ^ 2) -
        vFn u ^ 2 * (Complex.ofReal (Real.exp u) * uFn u ^ 2 +
          Complex.ofReal (Real.exp u) *
            (2 * uFn u ^ 1 * ((Complex.I * Complex.ofReal (Real.exp u)) *
              ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u))))
            = Complex.ofReal (Real.exp u) * uFn u ^ 2 * vFn u ^ 2 *
                ((↑Real.pi / 6) *
                  (Complex.ofReal (Real.exp (-u)) * EisensteinSeries.E2 (iyInv u) +
                    Complex.ofReal (Real.exp u) * EisensteinSeries.E2 (iy u)) - 1) := by
                  simp only [pow_one]
                  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
                  calc
                    2 * vFn u * ((-Complex.I * Complex.ofReal (Real.exp (-u))) *
                        ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iyInv u) * vFn u)) *
                      (Complex.ofReal (Real.exp u) * uFn u ^ 2) -
                    vFn u ^ 2 * (Complex.ofReal (Real.exp u) * uFn u ^ 2 +
                      Complex.ofReal (Real.exp u) *
                        (2 * uFn u * ((Complex.I * Complex.ofReal (Real.exp u)) *
                          ((↑Real.pi * Complex.I / 12) * EisensteinSeries.E2 (iy u) * uFn u))))
                        = Complex.ofReal (Real.exp u) * uFn u ^ 2 * vFn u ^ 2 *
                            (-(Complex.I * Complex.I) * ↑Real.pi / 6 *
                              (Complex.ofReal (Real.exp (-u)) * EisensteinSeries.E2 (iyInv u) +
                                Complex.ofReal (Real.exp u) * EisensteinSeries.E2 (iy u)) - 1) := by
                              ring
                    _ = Complex.ofReal (Real.exp u) * uFn u ^ 2 * vFn u ^ 2 *
                            ((↑Real.pi / 6) *
                              (Complex.ofReal (Real.exp (-u)) * EisensteinSeries.E2 (iyInv u) +
                                Complex.ofReal (Real.exp u) * EisensteinSeries.E2 (iy u)) - 1) := by
                              rw [hI]; ring
        _ = Complex.ofReal (Real.exp u) * uFn u ^ 2 * vFn u ^ 2 *
              ((↑Real.pi / 6) * (6 / ↑Real.pi) - 1) := by
                rw [hE2_inv]; ring_nf
        _ = 0 := by
                field_simp [hpi]
                ring
    rw [hNum0, zero_div] at hDiv
    exact hDiv
  have hg_diff : Differentiable ℝ g := fun u => (hg_deriv u).differentiableAt
  have hg_deriv_zero : ∀ u : ℝ, deriv g u = 0 := fun u => (hg_deriv u).deriv
  have hg_const : g (Real.log y) = g 0 :=
    is_const_of_deriv_eq_zero hg_diff hg_deriv_zero (Real.log y) 0
  have hg0 : g 0 = 1 := by
    dsimp [g, uFn, vFn, iy, iyInv]
    simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, one_mul]
    have hne : ModularForm.eta ((⟨Complex.I, by simp⟩ : UpperHalfPlane) : ℂ) ≠ 0 :=
      ModularForm.eta_ne_zero (by change 0 < Complex.I.im; simp)
    exact div_self (pow_ne_zero 2 hne)
  have hgy : g (Real.log y) = 1 := hg_const.trans hg0
  have hden_ne : Complex.ofReal (Real.exp (Real.log y)) * uFn (Real.log y) ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero (iy (Real.log y)).2))
  have hEq := (div_eq_one_iff_eq hden_ne).mp hgy
  have hExpLog : Real.exp (Real.log y) = y := Real.exp_log hy
  have hExpNegLog : Real.exp (-Real.log y) = y⁻¹ := by
    rw [Real.exp_neg, hExpLog]
  have hLHS_eq : vFn (Real.log y) = ModularForm.eta (Complex.I / (y : ℂ)) := by
    dsimp [vFn, iyInv]
    rw [hExpNegLog, Complex.ofReal_inv, div_eq_mul_inv]
  have hRHS_eq : uFn (Real.log y) = ModularForm.eta (Complex.I * (y : ℂ)) := by
    dsimp [uFn, iy]
    rw [hExpLog]
  rw [← hLHS_eq, ← hRHS_eq]
  simpa [hExpLog] using hEq

/-- Exact Fricke functional equation `K₁₁(t⁻¹) = t² K₁₁(t)` proved unconditionally
from `eta_sq_inv_pure_imag` applied at `y₁ = √11 · t` and `y₂ = t / √11`. -/
theorem K11_fricke {t : ℝ} (ht : 0 < t) :
    K11 t⁻¹ = t ^ 2 * K11 t := by
  have hs_pos : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : (Real.sqrt 11 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have hy1 : 0 < Real.sqrt 11 * t := mul_pos hs_pos ht
  have hy2 : 0 < t / Real.sqrt 11 := div_pos ht hs_pos
  have hInv1 := eta_sq_inv_pure_imag hy1
  have hInv2 := eta_sq_inv_pure_imag hy2
  have hTau1_inv : tau11 t⁻¹ = Complex.I / ((Real.sqrt 11 * t : ℝ) : ℂ) := by
    unfold tau11
    rw [Complex.ofReal_inv, Complex.ofReal_mul]
    field_simp [hs_ne, ht_ne]
  have hTau11_inv : 11 * tau11 t⁻¹ = Complex.I / ((t / Real.sqrt 11 : ℝ) : ℂ) := by
    unfold tau11
    rw [Complex.ofReal_inv, Complex.ofReal_div, show (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 from h11.symm]
    field_simp [hs_ne, ht_ne]
  have hTau11_pos : 11 * tau11 t = Complex.I * ((Real.sqrt 11 * t : ℝ) : ℂ) := by
    unfold tau11
    rw [Complex.ofReal_mul, show (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 from h11.symm]
    field_simp [hs_ne]
  have hTau1_pos : tau11 t = Complex.I * ((t / Real.sqrt 11 : ℝ) : ℂ) := by
    unfold tau11
    rw [Complex.ofReal_div]
    ring
  have hC :
      (ModularForm.eta (tau11 t⁻¹)) ^ 2 * (ModularForm.eta (11 * tau11 t⁻¹)) ^ 2 =
        Complex.ofReal (t ^ 2) *
          ((ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2) := by
    rw [hTau11_inv, hTau1_inv, hInv1, hInv2, ← hTau11_pos, ← hTau1_pos]
    push_cast
    have hProd : (Real.sqrt 11 * t) * (t / Real.sqrt 11) = t ^ 2 := by
      field_simp [hs_pos.ne']
    have hProdC :
        ((Real.sqrt 11 : ℂ) * (t : ℂ)) * ((t : ℂ) / (Real.sqrt 11 : ℂ)) =
          Complex.ofReal (t ^ 2) := by
      exact_mod_cast hProd
    calc
      ((Real.sqrt 11 : ℂ) * (t : ℂ) * ModularForm.eta (11 * tau11 t) ^ 2) *
          ((t : ℂ) / (Real.sqrt 11 : ℂ) * ModularForm.eta (tau11 t) ^ 2)
          = (((Real.sqrt 11 : ℂ) * (t : ℂ)) * ((t : ℂ) / (Real.sqrt 11 : ℂ))) *
              (ModularForm.eta (tau11 t) ^ 2 * ModularForm.eta (11 * tau11 t) ^ 2) := by ring
      _ = (t : ℂ) ^ 2 *
            (ModularForm.eta (tau11 t) ^ 2 * ModularForm.eta (11 * tau11 t) ^ 2) := by
              rw [hProdC, Complex.ofReal_pow]
  unfold K11
  rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem K11_complex_cont :
    ContinuousOn (fun t : ℝ => (K11 t : ℂ)) (Set.Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn K11_cont

theorem K11_complex_locInt :
    MeasureTheory.LocallyIntegrableOn (fun t : ℝ => (K11 t : ℂ)) (Set.Ioi 0) MeasureTheory.volume :=
  K11_complex_cont.locallyIntegrableOn measurableSet_Ioi

/-- Concrete super-polynomial decay `K₁₁(t) = O(t^(-b))` as `t → 0⁺` for every `b : ℝ`. -/
theorem K11_isBigO_rpow_zero (b : ℝ) :
    (fun t : ℝ => (K11 t : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ => t ^ (-b) := by
  let α : ℝ := 2 * Real.pi / Real.sqrt 11
  have hα_pos : 0 < α := by positivity
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp K11_exp_decay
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
  let C' : ℝ := C * ((N + 2).factorial : ℝ) / α ^ (N + 2)
  have hC'_pos : 0 < C' :=
    div_pos (mul_pos hC_pos hFac_pos) (pow_pos hα_pos (N + 2))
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
  have hK_inv : K11 t = (t⁻¹) ^ 2 * K11 t⁻¹ := by
    have hfr := K11_fricke (inv_pos.mpr ht_pos)
    simpa [inv_inv] using hfr
  have hExp_bound : |K11 t⁻¹| ≤ C * Real.exp (-α * t⁻¹) := by
    have h := hR t⁻¹ hR_le_inv
    have h1 : |K11 t⁻¹| ≤ C₀ * Real.exp (-α * t⁻¹) := by
      simpa [α, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.exp_pos _).le)
  have hFact :
      (α * t⁻¹) ^ (N + 2) / ((N + 2).factorial : ℝ) ≤ Real.exp (α * t⁻¹) :=
    Real.pow_div_factorial_le_exp (α * t⁻¹)
      (mul_nonneg hα_pos.le (inv_pos.mpr ht_pos).le) (N + 2)
  have hExp_le :
      Real.exp (-α * t⁻¹) ≤ ((N + 2).factorial : ℝ) / (α * t⁻¹) ^ (N + 2) := by
    rw [show -α * t⁻¹ = -(α * t⁻¹) by ring, Real.exp_neg]
    have hpos_lhs : 0 < (α * t⁻¹) ^ (N + 2) / ((N + 2).factorial : ℝ) :=
      div_pos (pow_pos (mul_pos hα_pos (inv_pos.mpr ht_pos)) (N + 2)) hFac_pos
    have hinv := (inv_le_inv₀ (Real.exp_pos _) hpos_lhs).mpr hFact
    simpa [inv_div] using hinv
  have hPow_le : t ^ N ≤ t ^ (-b) := by
    rw [← Real.rpow_natCast t N]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hN_ge_negb
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
  calc
    ‖(K11 t : ℂ)‖ = K11 t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (K11_pos ht_pos)]
    _ = (t⁻¹) ^ 2 * |K11 t⁻¹| := by
        rw [hK_inv, abs_of_pos (K11_pos (inv_pos.mpr ht_pos))]
    _ ≤ (t⁻¹) ^ 2 * (C * Real.exp (-α * t⁻¹)) :=
        mul_le_mul_of_nonneg_left hExp_bound (by positivity)
    _ ≤ (t⁻¹) ^ 2 * (C * (((N + 2).factorial : ℝ) / (α * t⁻¹) ^ (N + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp_le hC_pos.le) (by positivity)
    _ = C' * t ^ N := by
        dsimp only [C']
        rw [mul_pow, div_eq_mul_inv, mul_inv, inv_pow, inv_pow, inv_inv, pow_add t N 2]
        calc
          (t ^ 2)⁻¹ * (C * (↑(N + 2).factorial * ((α ^ (N + 2))⁻¹ * (t ^ N * t ^ 2))))
              = (C * ↑(N + 2).factorial * (α ^ (N + 2))⁻¹) * t ^ N * ((t ^ 2)⁻¹ * t ^ 2) := by
                  ring
          _ = (C * ↑(N + 2).factorial / α ^ (N + 2)) * t ^ N := by
                  rw [inv_mul_cancel₀ ht2, mul_one, ← div_eq_mul_inv]
    _ ≤ C' * t ^ (-b) := mul_le_mul_of_nonneg_left hPow_le hC'_pos.le
    _ = C' * ‖t ^ (-b)‖ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]

/-- Unconditional completed L-function `Λ₁₁(s)` of the actual eta-product `K₁₁`. -/
noncomputable def K11_lambda11 (s : ℂ) : ℂ :=
  mellin (fun t : ℝ => (K11 t : ℂ)) s

/-- Unconditional entirety of `Λ₁₁` on `ℂ`. -/
theorem K11_lambda11_entire : Differentiable ℂ K11_lambda11 := by
  intro s
  have hα : 0 < 2 * Real.pi / Real.sqrt 11 := by positivity
  exact mellin_differentiableAt_of_isBigO_rpow_exp hα
    K11_complex_locInt K11_exp_decay (K11_isBigO_rpow_zero (s.re - 1)) (by linarith)

/-- Unconditional functional equation `Λ₁₁(s) = Λ₁₁(2 - s)` on the actual eta-product `K₁₁`. -/
theorem K11_lambda11_functional_equation (s : ℂ) :
    K11_lambda11 s = K11_lambda11 (2 - s) := by
  unfold K11_lambda11
  have hEq :
      mellin (fun t : ℝ => (K11 t : ℂ)) s =
        mellin (fun t : ℝ => (t : ℂ) ^ (-2 : ℂ) • (K11 t⁻¹ : ℂ)) s := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    congr 1
    have ht_pos : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hfrC : (K11 t⁻¹ : ℂ) = (t : ℂ) ^ (2 : ℕ) * (K11 t : ℂ) := by
      exact_mod_cast K11_fricke ht_pos
    have hcpow : (t : ℂ) ^ (-2 : ℂ) = ((t : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg]
      norm_cast
    dsimp only
    rw [smul_eq_mul, hcpow, hfrC]
    field_simp [pow_ne_zero 2 ht_ne]
  rw [hEq, mellin_cpow_smul, mellin_comp_inv (fun t : ℝ => (K11 t : ℂ))]
  congr 1
  ring

/-- Unconditional analytic continuation `L₁₁(s)` of the actual eta-product `K₁₁`. -/
noncomputable def K11_L11 (s : ℂ) : ℂ :=
  ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) * K11_lambda11 s

/-- Unconditional entirety of `K11_L11` on `ℂ`. -/
theorem K11_L11_entire : Differentiable ℂ K11_L11 := by
  have hc_pos : 0 < 2 * Real.pi / Real.sqrt 11 := by positivity
  have hc_slit : ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hc_pos
  have h1 : Differentiable ℂ (fun s : ℂ => ((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) :=
    Differentiable.cpow (differentiable_const _) differentiable_id (fun _ => hc_slit)
  have h2 : Differentiable ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma
  have hdiv :
      K11_L11 =
        fun s : ℂ =>
          (((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s * (Complex.Gamma s)⁻¹) * K11_lambda11 s := by
    funext s
    simp [K11_L11, div_eq_mul_inv]
  rw [hdiv]
  exact (h1.mul h2).mul K11_lambda11_entire

theorem K11_integrableOn :
    MeasureTheory.IntegrableOn K11 (Set.Ioi 0) MeasureTheory.volume := by
  have hα : 0 < 2 * Real.pi / Real.sqrt 11 := by positivity
  have hMellinConv : MellinConvergent (fun t : ℝ => (K11 t : ℂ)) 1 :=
    mellinConvergent_of_isBigO_rpow_exp hα
      K11_complex_locInt K11_exp_decay (K11_isBigO_rpow_zero 0) (by norm_num)
  unfold MellinConvergent at hMellinConv
  have hEqOn :
      Set.EqOn (fun t : ℝ => (t : ℂ) ^ ((1 : ℂ) - 1) • (K11 t : ℂ))
        (fun t : ℝ => (K11 t : ℂ)) (Set.Ioi 0) := fun t _ => by simp
  have hIntC : MeasureTheory.IntegrableOn (fun t : ℝ => (K11 t : ℂ)) (Set.Ioi 0) MeasureTheory.volume :=
    hMellinConv.congr_fun hEqOn measurableSet_Ioi
  exact (Complex.reCLM.integrable_comp hIntC).congr
    (Filter.Eventually.of_forall fun t => Complex.ofReal_re (K11 t))

theorem K11_integral_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), K11 t := by
  have hIntR := K11_integrableOn
  have hNonneg : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), K11 t :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => (K11_pos ht).le
  refine lt_of_le_of_ne hNonneg fun hZero => ?_
  have hae : K11 =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (K11_pos ht).le)
      hIntR).mp hZero.symm
  change (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0), K11 t = 0) at hae
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi, MeasureTheory.ae_iff] at hae
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (t ∈ Set.Ioi 0 → K11 t = 0)} := by
    intro t ht
    simp only [Set.mem_setOf_eq, not_forall]
    exact ⟨ht.1, (K11_pos ht.1).ne'⟩
  have hle : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≤ 0 := by
    calc
      MeasureTheory.volume (Set.Ioc (0 : ℝ) 1)
          ≤ MeasureTheory.volume {t : ℝ | ¬ (t ∈ Set.Ioi 0 → K11 t = 0)} :=
            MeasureTheory.measure_mono hsub
      _ = 0 := hae
  rw [Real.volume_Ioc] at hle
  norm_num at hle

/-- Unconditional central nonvanishing (`r_an = 0`) on the actual eta-product `K₁₁`:
`K11_L11 1` is real and strictly positive. -/
theorem K11_L11_at_one_pos :
    0 < (K11_L11 1).re ∧ (K11_L11 1).im = 0 := by
  have h1 : K11_lambda11 1 = ∫ t in Set.Ioi (0 : ℝ), (K11 t : ℂ) := by
    unfold K11_lambda11 mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp
  have hcomm :
      ∫ t in Set.Ioi (0 : ℝ), (K11 t : ℂ) = ↑(∫ t in Set.Ioi (0 : ℝ), K11 t) := by
    simpa using Complex.ofRealCLM.integral_comp_comm K11_integrableOn
  have hL :
      K11_L11 1 =
        Complex.ofReal ((2 * Real.pi / Real.sqrt 11) * ∫ t in Set.Ioi (0 : ℝ), K11 t) := by
    unfold K11_L11
    rw [h1, hcomm, Complex.cpow_one, Complex.Gamma_one, div_one]
    push_cast
    rfl
  rw [hL, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (by positivity) K11_integral_pos, rfl⟩

theorem K11_L11_at_one_ne_zero : K11_L11 1 ≠ 0 := by
  intro h0
  have hre := K11_L11_at_one_pos.1
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre


/-! ## Section 5 (Front B): Universal `NaiveHeightQuadEstimate W` for ALL `W / ℚ` -/

/-- Point negation preserves the `x`-coordinate height on every `W : WeierstrassCurve ℚ`. -/
theorem rawXHeight_neg (W : WeierstrassCurve ℚ) (P : RationalPoints W) :
    rawXHeight W (-P) = rawXHeight W P := by
  cases P with
  | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : RationalPoints W) = 0 from rfl, neg_zero]
  | @some x y hns =>
      dsimp only [rawXHeight]
      rw [WeierstrassCurve.Affine.Point.neg_some]

theorem rawXHeight_zero_eq (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    rawXHeight W (0 : RationalPoints W) = 0 := by
  have hz := symNaiveHeight_zero W
  unfold symNaiveHeight at hz
  rw [neg_zero] at hz
  linarith

def qNatHeight (x : ℚ) : ℕ := max x.num.natAbs x.den

noncomputable def qLogHeight (x : ℚ) : ℝ := Real.log (qNatHeight x : ℝ)

lemma qNatHeight_pos (x : ℚ) : 0 < qNatHeight x := by
  dsimp only [qNatHeight]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero x.den_nz) (le_max_right _ _)

lemma qLogHeight_zero : qLogHeight 0 = 0 := by
  simp [qLogHeight, qNatHeight]

lemma qLogHeight_nonneg (x : ℚ) : 0 ≤ qLogHeight x := by
  dsimp only [qLogHeight]
  apply Real.log_nonneg
  exact_mod_cast Nat.succ_le_of_lt (qNatHeight_pos x)

lemma rat_num_eq_self_mul_den (q : ℚ) : (q.num : ℚ) = q * (q.den : ℚ) := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  conv_rhs => lhs; rw [← Rat.num_div_den q]
  exact (div_mul_cancel₀ _ hd).symm

theorem rawXHeight_some_eq_qLogHeight (W : WeierstrassCurve ℚ) {x y : ℚ}
    (hns : W.toAffine.Nonsingular x y) :
    rawXHeight W (WeierstrassCurve.Affine.Point.some hns : RationalPoints W) = qLogHeight x := by
  dsimp only [rawXHeight, qLogHeight, qNatHeight]

open Polynomial

/-- Doubling numerator polynomial `f₂(X) = X⁴ - b₄ X² - 2 b₆ X - b₈`. -/
noncomputable def f2Poly (W : WeierstrassCurve ℚ) : Polynomial ℚ :=
  X ^ 4 - C W.b₄ * X ^ 2 - 2 * C W.b₆ * X - C W.b₈

/-- Doubling denominator polynomial `g₂(X) = 4 X³ + b₂ X² + 2 b₄ X + b₆`. -/
noncomputable def g2Poly (W : WeierstrassCurve ℚ) : Polynomial ℚ :=
  4 * X ^ 3 + C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆

/-- First explicit Bézout cofactor `P₀(X)` in `P₀ · f₂ + Q₀ · g₂ = 62208 · Δ_W`. -/
noncomputable def f2BezoutP0 (W : WeierstrassCurve ℚ) : Polynomial ℚ :=
  let u : Polynomial ℚ := 12 * X + C W.b₂
  12 * 1728 * (-(u ^ 2) + 4 * C W.c₄)

/-- Second explicit Bézout cofactor `Q₀(X)` in `P₀ · f₂ + Q₀ · g₂ = 62208 · Δ_W`. -/
noncomputable def f2BezoutQ0 (W : WeierstrassCurve ℚ) : Polynomial ℚ :=
  let u : Polynomial ℚ := 12 * X + C W.b₂
  1728 * C W.b₂ * (-(u ^ 2) + 4 * C W.c₄) +
    432 * (u ^ 3 + 5 * C W.c₄ * u + 18 * C W.c₆)

/-- Exact universal resultant identity `P₀ · f₂ + Q₀ · g₂ = 62208 · Δ_W` in `ℚ[X]`
for **every** `W : WeierstrassCurve ℚ`. -/
theorem f2_g2_bezout_const (W : WeierstrassCurve ℚ) :
    f2BezoutP0 W * f2Poly W + f2BezoutQ0 W * g2Poly W = C (62208 * W.Δ) ∧
      (f2BezoutP0 W).natDegree ≤ 2 ∧ (f2BezoutQ0 W).natDegree ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [f2BezoutP0, f2BezoutQ0, f2Poly, g2Poly,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  · dsimp only [f2BezoutP0]
    compute_degree!
  · dsimp only [f2BezoutQ0]
    compute_degree!

/-- Degree-3 Bézout pairs `(A, B)` and `(C_p, D_p)` for `f₂` and `g₂` over `ℚ[X]`:
`A * f₂ + B * g₂ = 1` and `C_p * f₂ + D_p * g₂ = X⁷`. -/
theorem f2_g2_bezout_one_and_pow (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ A B C_p D_p : Polynomial ℚ,
      A * f2Poly W + B * g2Poly W = 1 ∧
      C_p * f2Poly W + D_p * g2Poly W = X ^ 7 ∧
      A.natDegree ≤ 3 ∧ B.natDegree ≤ 3 ∧ C_p.natDegree ≤ 3 ∧ D_p.natDegree ≤ 3 := by
  obtain ⟨hId, hP0_deg, hQ0_deg⟩ := f2_g2_bezout_const W
  have hΔ_ne : W.Δ ≠ 0 := (WeierstrassCurve.isUnit_Δ W).ne_zero
  have hScale_ne : (62208 * W.Δ : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hΔ_ne
  let invS : Polynomial ℚ := C (62208 * W.Δ)⁻¹
  let A : Polynomial ℚ := invS * f2BezoutP0 W
  let B : Polynomial ℚ := invS * f2BezoutQ0 W
  have hAB : A * f2Poly W + B * g2Poly W = 1 := by
    dsimp only [A, B, invS]
    calc
      C (62208 * W.Δ)⁻¹ * f2BezoutP0 W * f2Poly W +
          C (62208 * W.Δ)⁻¹ * f2BezoutQ0 W * g2Poly W
          = C (62208 * W.Δ)⁻¹ * (f2BezoutP0 W * f2Poly W + f2BezoutQ0 W * g2Poly W) := by ring
      _ = C (62208 * W.Δ)⁻¹ * C (62208 * W.Δ) := by rw [hId]
      _ = C ((62208 * W.Δ)⁻¹ * (62208 * W.Δ)) := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hScale_ne, map_one]
  have hA_deg : A.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (by omega)
  have hB_deg : B.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans hQ0_deg
  have hf2_deg : (f2Poly W).natDegree = 4 := by
    have hlow : (C W.b₄ * X ^ 2 + 2 * C W.b₆ * X + C W.b₈).natDegree <
        (X ^ 4 : Polynomial ℚ).natDegree := by
      rw [natDegree_X_pow]
      have hle : (C W.b₄ * X ^ 2 + 2 * C W.b₆ * X + C W.b₈).natDegree ≤ 2 := by compute_degree!
      omega
    have heq : f2Poly W = X ^ 4 - (C W.b₄ * X ^ 2 + 2 * C W.b₆ * X + C W.b₈) := by
      dsimp only [f2Poly]; ring
    rw [heq, natDegree_sub_eq_left_of_natDegree_lt hlow, natDegree_X_pow]
  have hg2_deg : (g2Poly W).natDegree = 3 := by
    have h4 : (4 * X ^ 3 : Polynomial ℚ).natDegree = 3 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · compute_degree!
      · rw [← C_ofNat, coeff_C_mul, coeff_X_pow]; norm_num
    have hlow : (C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆).natDegree <
        (4 * X ^ 3 : Polynomial ℚ).natDegree := by
      rw [h4]
      have hle : (C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆).natDegree ≤ 2 := by compute_degree!
      omega
    have heq : g2Poly W = 4 * X ^ 3 + (C W.b₂ * X ^ 2 + 2 * C W.b₄ * X + C W.b₆) := by
      dsimp only [g2Poly]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hlow, h4]
  have hf2_ne : f2Poly W ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf2_deg; omega
  have hg2_ne : g2Poly W ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hg2_deg; omega
  let Q_div : Polynomial ℚ := X ^ 7 / f2Poly W
  let R_rem : Polynomial ℚ := X ^ 7 % f2Poly W
  have hDivMod1 : f2Poly W * Q_div + R_rem = X ^ 7 := EuclideanDomain.div_add_mod _ _
  have hR_lt : R_rem.natDegree < 4 := by
    rw [← hf2_deg]
    exact natDegree_mod_lt _ (by rw [hf2_deg]; omega)
  have hQ_div_deg : Q_div.natDegree ≤ 3 := by
    by_cases hQ0 : Q_div = 0
    · simp [hQ0]
    · have hMulDeg : (f2Poly W * Q_div).natDegree = 7 := by
        have hSub : f2Poly W * Q_div = X ^ 7 - R_rem := eq_sub_of_add_eq hDivMod1
        rw [hSub, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
          natDegree_X_pow]
      rw [natDegree_mul hf2_ne hQ0, hf2_deg] at hMulDeg
      omega
  let A1 : Polynomial ℚ := (R_rem * A) % g2Poly W
  let q1 : Polynomial ℚ := (R_rem * A) / g2Poly W
  let B1 : Polynomial ℚ := R_rem * B + q1 * f2Poly W
  have hA1_lt : A1.natDegree < 3 := by
    rw [← hg2_deg]
    exact natDegree_mod_lt _ (by rw [hg2_deg]; omega)
  have hDivMod2 : g2Poly W * q1 + A1 = R_rem * A := EuclideanDomain.div_add_mod _ _
  have hA1B1 : A1 * f2Poly W + B1 * g2Poly W = R_rem := by
    dsimp only [B1]
    calc
      A1 * f2Poly W + (R_rem * B + q1 * f2Poly W) * g2Poly W
          = (g2Poly W * q1 + A1) * f2Poly W + R_rem * (B * g2Poly W) := by ring
      _ = (R_rem * A) * f2Poly W + R_rem * (B * g2Poly W) := by rw [hDivMod2]
      _ = R_rem * (A * f2Poly W + B * g2Poly W) := by ring
      _ = R_rem := by rw [hAB, mul_one]
  have hB1_deg : B1.natDegree ≤ 3 := by
    by_cases hB0 : B1 = 0
    · simp [hB0]
    · have hMulDeg : (B1 * g2Poly W).natDegree ≤ 6 := by
        have hEq : B1 * g2Poly W = R_rem - A1 * f2Poly W := eq_sub_of_add_eq' hA1B1
        rw [hEq]
        refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
        exact (natDegree_mul_le).trans (by omega)
      rw [natDegree_mul hB0 hg2_ne, hg2_deg] at hMulDeg
      omega
  let C_p : Polynomial ℚ := Q_div + A1
  refine ⟨A, B, C_p, B1, hAB, ?_, hA_deg, hB_deg, ?_, hB1_deg⟩
  · dsimp only [C_p]
    calc
      (Q_div + A1) * f2Poly W + B1 * g2Poly W
          = f2Poly W * Q_div + (A1 * f2Poly W + B1 * g2Poly W) := by ring
      _ = f2Poly W * Q_div + R_rem := by rw [hA1B1]
      _ = X ^ 7 := hDivMod1
  · exact (natDegree_add_le _ _).trans (max_le hQ_div_deg (by omega))

/-! ### Explicit Doubling & Vieta Addition Formulas on `WeierstrassCurve ℚ` -/

lemma g2Poly_eval_eq_sq (W : WeierstrassCurve ℚ) {x y : ℚ}
    (hns : W.toAffine.Nonsingular x y) :
    (g2Poly W).eval x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
  have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
      x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
    (W.toAffine.equation_iff x y).mp ((W.toAffine.nonsingular_iff x y).mp hns).1
  have hpoly : (g2Poly W).eval x =
      4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + (W.a₁ * x + W.a₃) ^ 2 := by
    dsimp only [g2Poly, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    ring
  rw [hpoly, ← heq]
  ring

theorem double_x_coord_cases (W : WeierstrassCurve ℚ) {x y : ℚ}
    (hns : W.toAffine.Nonsingular x y) :
    (((2 : ℕ) • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W)) = 0 ∧
      (g2Poly W).eval x = 0) ∨
    (∃ x₂ y₂, ∃ h₂ : W.toAffine.Nonsingular x₂ y₂,
      ((2 : ℕ) • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W)) =
        WeierstrassCurve.Affine.Point.some h₂ ∧
      (g2Poly W).eval x ≠ 0 ∧
      x₂ = (f2Poly W).eval x / (g2Poly W).eval x) := by
  by_cases hy : y = W.toAffine.negY x y
  · left
    refine ⟨?_, ?_⟩
    · rw [two_nsmul]; exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    · rw [g2Poly_eval_eq_sq W hns]
      dsimp only [WeierstrassCurve.Affine.negY] at hy
      have hψ : 2 * y + W.a₁ * x + W.a₃ = 0 := by linarith
      rw [hψ, zero_pow (by norm_num)]
  · right
    have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y).mp ((W.toAffine.nonsingular_iff x y).mp hns).1
    have hψ : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0; apply hy; dsimp only [WeierstrassCurve.Affine.negY]; linarith
    have hg2_sq := g2Poly_eval_eq_sq W hns
    have hg2_ne : (g2Poly W).eval x ≠ 0 := by rw [hg2_sq]; exact pow_ne_zero 2 hψ
    cases h2P : ((2 : ℕ) • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W)) with
    | zero =>
        exfalso
        rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h2P
        cases h2P
    | @some x₂ y₂ h₂ =>
        have h2P_eq := h2P
        rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h2P_eq
        obtain ⟨hx2, -⟩ := WeierstrassCurve.Affine.Point.some.inj h2P_eq
        refine ⟨x₂, y₂, h₂, rfl, hg2_ne, ?_⟩
        rw [← hx2, hg2_sq, eq_div_iff (pow_ne_zero 2 hψ)]
        have hsl : W.toAffine.slope x x y y =
            (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
          rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy]
          dsimp only [WeierstrassCurve.Affine.negY]; ring_nf
        dsimp only [WeierstrassCurve.Affine.addX]
        rw [hsl]
        let num := 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y
        let den := 2 * y + W.a₁ * x + W.a₃
        have hcancel : (num / den) * den = num := div_mul_cancel₀ _ hψ
        have hid :
            ((num / den) ^ 2 + W.a₁ * (num / den) - W.a₂ - x - x) * den ^ 2 =
            (f2Poly W).eval x - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) *
              ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
          calc
            ((num / den) ^ 2 + W.a₁ * (num / den) - W.a₂ - x - x) * den ^ 2
                = ((num / den) * den) ^ 2 + W.a₁ * ((num / den) * den) * den -
                    (W.a₂ + x + x) * den ^ 2 := by ring
            _ = num ^ 2 + W.a₁ * num * den - (W.a₂ + x + x) * den ^ 2 := by rw [hcancel]
            _ = _ := by
                  dsimp only [num, den, f2Poly, WeierstrassCurve.b₄,
                    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
                  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
                  ring
        rw [hid, heq, sub_self, mul_zero, sub_zero]

theorem vieta_sum_prod_formulas (W : WeierstrassCurve ℚ)
    {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hPQ : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) ≠
      WeierstrassCurve.Affine.Point.some h₂)
    (hPnegQ : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) ≠
      -WeierstrassCurve.Affine.Point.some h₂) :
    x₁ ≠ x₂ ∧
    ∃ x₃ y₃, ∃ h₃ : W.toAffine.Nonsingular x₃ y₃,
    ∃ x₄ y₄, ∃ h₄ : W.toAffine.Nonsingular x₄ y₄,
      (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) +
        WeierstrassCurve.Affine.Point.some h₂ =
          WeierstrassCurve.Affine.Point.some h₃ ∧
      (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) -
        WeierstrassCurve.Affine.Point.some h₂ =
          WeierstrassCurve.Affine.Point.some h₄ ∧
      (x₁ - x₂) ^ 2 * (x₃ + x₄) =
        2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ ∧
      (x₁ - x₂) ^ 2 * (x₃ * x₄) =
        x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ := by
  have heq₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ =
      x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ :=
    (W.toAffine.equation_iff x₁ y₁).mp ((W.toAffine.nonsingular_iff x₁ y₁).mp h₁).1
  have heq₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ =
      x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (W.toAffine.equation_iff x₂ y₂).mp ((W.toAffine.nonsingular_iff x₂ y₂).mp h₂).1
  have hxne : x₁ ≠ x₂ := by
    intro hx; subst hx
    have hdiff : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) = 0 := by
      calc
        (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃)
            = (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁) -
                (y₂ ^ 2 + W.a₁ * x₁ * y₂ + W.a₃ * y₂) := by ring
        _ = 0 := by rw [heq₁, heq₂, sub_self]
    rcases mul_eq_zero.mp hdiff with hy | hy
    · have hy_eq : y₁ = y₂ := sub_eq_zero.mp hy
      subst hy_eq; exact hPQ rfl
    · have hy_neg : y₂ = W.toAffine.negY x₁ y₁ := by
        dsimp only [WeierstrassCurve.Affine.negY]; linarith
      subst hy_neg; apply hPnegQ
      have hQnegP : (WeierstrassCurve.Affine.Point.some h₂ : RationalPoints W) =
          -(WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
      rw [hQnegP, neg_neg]
  have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
  cases hPQ_eq : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) +
      WeierstrassCurve.Affine.Point.some h₂ with
  | zero =>
      exfalso
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hPQ_eq
      cases hPQ_eq
  | @some x₃ y₃ h₃ =>
      cases hPmQ_eq : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) -
          WeierstrassCurve.Affine.Point.some h₂ with
      | zero =>
          exfalso
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hPmQ_eq
          cases hPmQ_eq
      | @some x₄ y₄ h₄ =>
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hPQ_eq
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
            WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hPmQ_eq
          obtain ⟨hx3, -⟩ := WeierstrassCurve.Affine.Point.some.inj hPQ_eq
          obtain ⟨hx4, -⟩ := WeierstrassCurve.Affine.Point.some.inj hPmQ_eq
          have hsl1 : W.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
            rw [WeierstrassCurve.Affine.slope, if_neg hxne]
          have hsl2 : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) =
              (y₁ + y₂ + W.a₁ * x₂ + W.a₃) / (x₁ - x₂) := by
            rw [WeierstrassCurve.Affine.slope, if_neg hxne]
            dsimp only [WeierstrassCurve.Affine.negY]; ring
          have hSum : (x₁ - x₂) ^ 2 * (x₃ + x₄) =
              2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ := by
            rw [← hx3, ← hx4]
            dsimp only [WeierstrassCurve.Affine.addX]
            rw [hsl1, hsl2]
            have hid :
                (x₁ - x₂) ^ 2 *
                    ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 + W.a₁ * ((y₁ - y₂) / (x₁ - x₂)) - W.a₂ - x₁ - x₂) +
                      (((y₁ + y₂ + W.a₁ * x₂ + W.a₃) / (x₁ - x₂)) ^ 2 +
                        W.a₁ * ((y₁ + y₂ + W.a₁ * x₂ + W.a₃) / (x₁ - x₂)) - W.a₂ - x₁ - x₂)) -
                  (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) =
                2 * ((y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁) -
                    (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) +
                  2 * ((y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂) -
                    (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆)) := by
              dsimp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
              field_simp [hdx_ne]; ring
            rw [heq₁, heq₂, sub_self, sub_self, mul_zero, add_zero] at hid
            exact sub_eq_zero.mp hid
          refine ⟨hxne, x₃, y₃, h₃, x₄, y₄, h₄, rfl, rfl, hSum, ?_⟩
          have hDiff : (x₁ - x₂) ^ 2 * (x₃ - x₄) =
              -(2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃) := by
            rw [← hx3, ← hx4]
            dsimp only [WeierstrassCurve.Affine.addX]
            rw [hsl1, hsl2]; field_simp [hdx_ne]; ring
          have hg1 : (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 = (g2Poly W).eval x₁ :=
            (g2Poly_eval_eq_sq W h₁).symm
          have hg2 : (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 = (g2Poly W).eval x₂ :=
            (g2Poly_eval_eq_sq W h₂).symm
          have h4Prod : 4 * (x₁ - x₂) ^ 4 * (x₃ * x₄) =
              4 * (x₁ - x₂) ^ 2 * (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) := by
            calc
              4 * (x₁ - x₂) ^ 4 * (x₃ * x₄)
                  = ((x₁ - x₂) ^ 2 * (x₃ + x₄)) ^ 2 - ((x₁ - x₂) ^ 2 * (x₃ - x₄)) ^ 2 := by ring
              _ = (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ^ 2 -
                    ((2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 * (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2) := by
                      rw [hSum, hDiff]; ring
              _ = (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ^ 2 -
                    ((g2Poly W).eval x₁ * (g2Poly W).eval x₂) := by rw [hg1, hg2]
              _ = 4 * (x₁ - x₂) ^ 2 * (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) := by
                    have hbr : 4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 := by
                      dsimp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄,
                        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
                      ring
                    dsimp only [g2Poly]
                    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
                    linear_combination (x₁ - x₂) ^ 2 * hbr
          have h4dx_ne : 4 * (x₁ - x₂) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hdx_ne)
          exact mul_left_cancel₀ h4dx_ne (by linear_combination h4Prod)

/-! ### Integer Homogenization & Unconditional Height Estimates -/

def polyDenom (p : Polynomial ℚ) (d : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (d + 1), (p.coeff j).den

lemma polyDenom_pos (p : Polynomial ℚ) (d : ℕ) : 0 < polyDenom p d := by
  dsimp only [polyDenom]
  exact Finset.prod_pos fun j _ => Nat.pos_of_ne_zero (p.coeff j).den_nz

lemma coeff_den_dvd_polyDenom (p : Polynomial ℚ) (d j : ℕ) (hj : j ≤ d) :
    (p.coeff j).den ∣ polyDenom p d :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

def scaledInt (D : ℕ) (q : ℚ) : ℤ :=
  ((D / q.den : ℕ) : ℤ) * q.num

lemma scaledInt_cast_eq (D : ℕ) (q : ℚ) (hdvd : q.den ∣ D) :
    ((scaledInt D q : ℤ) : ℚ) = (D : ℚ) * q := by
  dsimp only [scaledInt]
  have hD : D = q.den * (D / q.den) := (Nat.mul_div_cancel' hdvd).symm
  push_cast
  calc
    ((D / q.den : ℕ) : ℚ) * (q.num : ℚ)
        = ((D / q.den : ℕ) : ℚ) * (q * (q.den : ℚ)) := by rw [rat_num_eq_self_mul_den q]
    _ = (((q.den * (D / q.den) : ℕ) : ℚ)) * q := by push_cast; ring
    _ = (D : ℚ) * q := by rw [← hD]

def polyHomogInt (D : ℕ) (p : Polynomial ℚ) (d : ℕ) (a : ℤ) (b : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d + 1), scaledInt D (p.coeff j) * a ^ j * (b : ℤ) ^ (d - j)

def polyCoefL1 (D : ℕ) (p : Polynomial ℚ) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (d + 1), (scaledInt D (p.coeff j)).natAbs

lemma polyHomogInt_eq (D : ℕ) (p : Polynomial ℚ) (d : ℕ)
    (hp : p.natDegree ≤ d) (hD : ∀ j ≤ d, (p.coeff j).den ∣ D)
    (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ((polyHomogInt D p d a b : ℤ) : ℚ) =
      (D : ℚ) * (b : ℚ) ^ d * p.eval ((a : ℚ) / (b : ℚ)) := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have heval : p.eval ((a : ℚ) / (b : ℚ)) =
      ∑ j ∈ Finset.range (d + 1), p.coeff j * ((a : ℚ) / (b : ℚ)) ^ j := by
    change p.eval₂ (RingHom.id ℚ) ((a : ℚ) / (b : ℚ)) = _
    rw [Polynomial.eval₂_eq_sum_range' (RingHom.id ℚ) (Nat.lt_succ_of_le hp) _]
    simp only [RingHom.id_apply]
  rw [heval]
  dsimp only [polyHomogInt]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [scaledInt_cast_eq D (p.coeff j) (hD j hj_le)]
  have hpow : (b : ℚ) ^ d = (b : ℚ) ^ j * (b : ℚ) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj_le]
  rw [hpow, div_pow]
  field_simp [hbQ]

lemma int_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma polyHomogInt_natAbs_le (D : ℕ) (p : Polynomial ℚ) (d : ℕ)
    (a : ℤ) (b : ℕ) :
    (polyHomogInt D p d a b).natAbs ≤ polyCoefL1 D p d * (max a.natAbs b) ^ d := by
  dsimp only [polyHomogInt, polyCoefL1]
  refine (int_natAbs_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
  have h1 : a.natAbs ^ j ≤ (max a.natAbs b) ^ j := Nat.pow_le_pow_left (le_max_left _ _) j
  have h2 : b ^ (d - j) ≤ (max a.natAbs b) ^ (d - j) :=
    Nat.pow_le_pow_left (le_max_right _ _) (d - j)
  calc
    (scaledInt D (p.coeff j)).natAbs * a.natAbs ^ j * b ^ (d - j)
        ≤ (scaledInt D (p.coeff j)).natAbs * (max a.natAbs b) ^ j * (max a.natAbs b) ^ (d - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = (scaledInt D (p.coeff j)).natAbs * ((max a.natAbs b) ^ j * (max a.natAbs b) ^ (d - j)) := by
          ring
    _ = (scaledInt D (p.coeff j)).natAbs * (max a.natAbs b) ^ d := by
          rw [← pow_add, Nat.add_sub_cancel' hj_le]

noncomputable def doubleLowConstNat (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ :=
  let h := f2_g2_bezout_one_and_pow W
  let A := h.choose
  let B := h.choose_spec.choose
  let C_p := h.choose_spec.choose_spec.choose
  let D_p := h.choose_spec.choose_spec.choose_spec.choose
  let D2 := polyDenom A 3 * polyDenom B 3 * polyDenom C_p 3 * polyDenom D_p 3
  max (polyCoefL1 D2 A 3 + polyCoefL1 D2 B 3) (polyCoefL1 D2 C_p 3 + polyCoefL1 D2 D_p 3) + 1

lemma doubleLowConstNat_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 < doubleLowConstNat W := by
  dsimp only [doubleLowConstNat]; omega

theorem rawXHeight_double_lower_bound (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    4 * rawXHeight W P - Real.log (doubleLowConstNat W : ℝ) ≤
      rawXHeight W ((2 : ℕ) • P) := by
  cases P with
  | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : RationalPoints W) = 0 from rfl,
        smul_zero, rawXHeight_zero_eq W]
      have hC_ge : (1 : ℝ) ≤ (doubleLowConstNat W : ℝ) := by
        exact_mod_cast doubleLowConstNat_pos W
      linarith [Real.log_nonneg hC_ge]
  | @some x y hns =>
      rw [rawXHeight_some_eq_qLogHeight W hns]
      let hEx := f2_g2_bezout_one_and_pow W
      let A := hEx.choose
      let B := hEx.choose_spec.choose
      let C_p := hEx.choose_spec.choose_spec.choose
      let D_p := hEx.choose_spec.choose_spec.choose_spec.choose
      have hSpec := hEx.choose_spec.choose_spec.choose_spec.choose_spec
      rcases hSpec with ⟨hAB, hCpDp, hA_deg, hB_deg, hCp_deg, hDp_deg⟩
      let D1 := polyDenom (f2Poly W) 4 * polyDenom (g2Poly W) 4
      let D2 := polyDenom A 3 * polyDenom B 3 * polyDenom C_p 3 * polyDenom D_p 3
      have hD1_pos : 0 < D1 := mul_pos (polyDenom_pos _ _) (polyDenom_pos _ _)
      have hD2_pos : 0 < D2 :=
        mul_pos (mul_pos (mul_pos (polyDenom_pos _ _) (polyDenom_pos _ _)) (polyDenom_pos _ _))
          (polyDenom_pos _ _)
      have hD1D2_pos : 0 < D1 * D2 := mul_pos hD1_pos hD2_pos
      have hf2_deg : (f2Poly W).natDegree ≤ 4 := by dsimp only [f2Poly]; compute_degree!
      have hg2_deg : (g2Poly W).natDegree ≤ 4 := by dsimp only [g2Poly]; compute_degree!
      have hDf2 : ∀ j ≤ 4, ((f2Poly W).coeff j).den ∣ D1 := fun j hj =>
        dvd_mul_of_dvd_left (coeff_den_dvd_polyDenom _ 4 j hj) _
      have hDg2 : ∀ j ≤ 4, ((g2Poly W).coeff j).den ∣ D1 := fun j hj =>
        dvd_mul_of_dvd_right (coeff_den_dvd_polyDenom _ 4 j hj) _
      have hDA : ∀ j ≤ 3, (A.coeff j).den ∣ D2 := fun j hj =>
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (coeff_den_dvd_polyDenom _ 3 j hj) _) _) _
      have hDB : ∀ j ≤ 3, (B.coeff j).den ∣ D2 := fun j hj =>
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (coeff_den_dvd_polyDenom _ 3 j hj) _) _) _
      have hDCp : ∀ j ≤ 3, (C_p.coeff j).den ∣ D2 := fun j hj =>
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (coeff_den_dvd_polyDenom _ 3 j hj) _) _
      have hDDp : ∀ j ≤ 3, (D_p.coeff j).den ∣ D2 := fun j hj =>
        dvd_mul_of_dvd_right (coeff_den_dvd_polyDenom _ 3 j hj) _
      let a := x.num
      let b := x.den
      have hb_nz : b ≠ 0 := x.den_nz
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_nz
      have hcop : a.natAbs.Coprime b := x.reduced
      have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
      let F2 := polyHomogInt D1 (f2Poly W) 4 a b
      let G2 := polyHomogInt D1 (g2Poly W) 4 a b
      let A_int := polyHomogInt D2 A 3 a b
      let B_int := polyHomogInt D2 B 3 a b
      let C_int := polyHomogInt D2 C_p 3 a b
      let D_int := polyHomogInt D2 D_p 3 a b
      have hF2_eq : (F2 : ℚ) = (D1 : ℚ) * (b : ℚ) ^ 4 * (f2Poly W).eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D1 (f2Poly W) 4 hf2_deg hDf2 a hb_nz
      have hG2_eq : (G2 : ℚ) = (D1 : ℚ) * (b : ℚ) ^ 4 * (g2Poly W).eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D1 (g2Poly W) 4 hg2_deg hDg2 a hb_nz
      have hA_eq : (A_int : ℚ) = (D2 : ℚ) * (b : ℚ) ^ 3 * A.eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D2 A 3 hA_deg hDA a hb_nz
      have hB_eq : (B_int : ℚ) = (D2 : ℚ) * (b : ℚ) ^ 3 * B.eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D2 B 3 hB_deg hDB a hb_nz
      have hC_eq : (C_int : ℚ) = (D2 : ℚ) * (b : ℚ) ^ 3 * C_p.eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D2 C_p 3 hCp_deg hDCp a hb_nz
      have hD_eq : (D_int : ℚ) = (D2 : ℚ) * (b : ℚ) ^ 3 * D_p.eval x := by
        rw [hx_eq]; exact polyHomogInt_eq D2 D_p 3 hDp_deg hDDp a hb_nz
      have hBez1 : A_int * F2 + B_int * G2 = (D1 * D2 : ℤ) * (b : ℤ) ^ 7 := by
        have hAB_eval : A.eval x * (f2Poly W).eval x + B.eval x * (g2Poly W).eval x = 1 := by
          dsimp only [A, B]; simpa using congrArg (eval x) hAB
        have hQ : ((A_int * F2 + B_int * G2 : ℤ) : ℚ) = (((D1 * D2 : ℤ) * (b : ℤ) ^ 7 : ℤ) : ℚ) := by
          push_cast; rw [hA_eq, hB_eq, hF2_eq, hG2_eq]
          calc
            (D2 : ℚ) * (b : ℚ) ^ 3 * A.eval x * ((D1 : ℚ) * (b : ℚ) ^ 4 * (f2Poly W).eval x) +
                (D2 : ℚ) * (b : ℚ) ^ 3 * B.eval x * ((D1 : ℚ) * (b : ℚ) ^ 4 * (g2Poly W).eval x)
                = (D1 : ℚ) * (D2 : ℚ) * (b : ℚ) ^ 7 *
                    (A.eval x * (f2Poly W).eval x + B.eval x * (g2Poly W).eval x) := by ring
            _ = (D1 : ℚ) * (D2 : ℚ) * (b : ℚ) ^ 7 := by rw [hAB_eval, mul_one]
        exact Int.cast_injective hQ
      have hBez2 : C_int * F2 + D_int * G2 = (D1 * D2 : ℤ) * a ^ 7 := by
        have hCpDp_eval : C_p.eval x * (f2Poly W).eval x + D_p.eval x * (g2Poly W).eval x = x ^ 7 := by
          dsimp only [C_p, D_p]; simpa using congrArg (eval x) hCpDp
        have hQ : ((C_int * F2 + D_int * G2 : ℤ) : ℚ) = (((D1 * D2 : ℤ) * a ^ 7 : ℤ) : ℚ) := by
          push_cast; rw [hC_eq, hD_eq, hF2_eq, hG2_eq]
          calc
            (D2 : ℚ) * (b : ℚ) ^ 3 * C_p.eval x * ((D1 : ℚ) * (b : ℚ) ^ 4 * (f2Poly W).eval x) +
                (D2 : ℚ) * (b : ℚ) ^ 3 * D_p.eval x * ((D1 : ℚ) * (b : ℚ) ^ 4 * (g2Poly W).eval x)
                = (D1 : ℚ) * (D2 : ℚ) * (b : ℚ) ^ 7 *
                    (C_p.eval x * (f2Poly W).eval x + D_p.eval x * (g2Poly W).eval x) := by ring
            _ = (D1 : ℚ) * (D2 : ℚ) * (b : ℚ) ^ 7 * (((a : ℚ) / (b : ℚ)) ^ 7) := by
                rw [hCpDp_eval, ← hx_eq]
            _ = (D1 : ℚ) * (D2 : ℚ) * (a : ℚ) ^ 7 := by rw [div_pow]; field_simp [hbQ]
        exact Int.cast_injective hQ
      let M := qNatHeight x
      have hM_pos : 0 < M := qNatHeight_pos x
      have hCA : A_int.natAbs ≤ polyCoefL1 D2 A 3 * M ^ 3 := polyHomogInt_natAbs_le D2 A 3 a b
      have hCB : B_int.natAbs ≤ polyCoefL1 D2 B 3 * M ^ 3 := polyHomogInt_natAbs_le D2 B 3 a b
      have hCC : C_int.natAbs ≤ polyCoefL1 D2 C_p 3 * M ^ 3 := polyHomogInt_natAbs_le D2 C_p 3 a b
      have hCD : D_int.natAbs ≤ polyCoefL1 D2 D_p 3 * M ^ 3 := polyHomogInt_natAbs_le D2 D_p 3 a b
      let C_coef := doubleLowConstNat W
      have hCA_le : polyCoefL1 D2 A 3 + polyCoefL1 D2 B 3 ≤ C_coef := by
        dsimp only [C_coef, doubleLowConstNat]; exact Nat.le_trans (le_max_left _ _) (Nat.le_succ _)
      have hCC_le : polyCoefL1 D2 C_p 3 + polyCoefL1 D2 D_p 3 ≤ C_coef := by
        dsimp only [C_coef, doubleLowConstNat]; exact Nat.le_trans (le_max_right _ _) (Nat.le_succ _)
      have hcop7 : (a.natAbs ^ 7).Coprime (b ^ 7) := hcop.pow 7 7
      rcases double_x_coord_cases W hns with ⟨h2P_zero, hg2_zero⟩ | ⟨x₂, y₂, h₂, h2P_some, hg2_ne, hx2_eq⟩
      · rw [h2P_zero, rawXHeight_zero_eq W]
        have hG2_zero : G2 = 0 := Int.cast_injective (by rw [hG2_eq, hg2_zero, mul_zero]; rfl)
        rw [hG2_zero, mul_zero, add_zero] at hBez1 hBez2
        have hF2_dvd1 : F2.natAbs ∣ D1 * D2 * b ^ 7 := by
          have : F2.natAbs ∣ (A_int * F2).natAbs := by rw [Int.natAbs_mul]; exact dvd_mul_left _ _
          rw [hBez1] at this
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
          exact this
        have hF2_dvd2 : F2.natAbs ∣ D1 * D2 * a.natAbs ^ 7 := by
          have : F2.natAbs ∣ (C_int * F2).natAbs := by rw [Int.natAbs_mul]; exact dvd_mul_left _ _
          rw [hBez2] at this
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
          exact this
        have hF2_dvd : F2.natAbs ∣ D1 * D2 := by
          have hgcd : Nat.gcd (D1 * D2 * a.natAbs ^ 7) (D1 * D2 * b ^ 7) = D1 * D2 := by
            rw [Nat.gcd_mul_left, hcop7.gcd_eq_one, mul_one]
          rw [← hgcd]; exact Nat.dvd_gcd hF2_dvd2 hF2_dvd1
        have hF2_le : F2.natAbs ≤ D1 * D2 := Nat.le_of_dvd hD1D2_pos hF2_dvd
        have hbd_b : D1 * D2 * b ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) := by
          have hEq : D1 * D2 * b ^ 7 = A_int.natAbs * F2.natAbs := by
            have := congrArg Int.natAbs hBez1.symm
            simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
          rw [hEq]
          exact (Nat.mul_le_mul hCA hF2_le).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) hCA_le)))
        have hbd_a : D1 * D2 * a.natAbs ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) := by
          have hEq : D1 * D2 * a.natAbs ^ 7 = C_int.natAbs * F2.natAbs := by
            have := congrArg Int.natAbs hBez2.symm
            simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
          rw [hEq]
          exact (Nat.mul_le_mul hCC hF2_le).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) hCC_le)))
        have hbd_M : D1 * D2 * M ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) := by
          rcases le_total a.natAbs b with hab | hba
          · have hM_eq : M = b := max_eq_right hab
            conv_lhs => rw [hM_eq]
            exact hbd_b
          · have hM_eq : M = a.natAbs := max_eq_left hba
            conv_lhs => rw [hM_eq]
            exact hbd_a
        have hM4_le : M ^ 4 ≤ C_coef := by
          have hM7 : D1 * D2 * M ^ 3 * M ^ 4 ≤ D1 * D2 * M ^ 3 * C_coef := by
            calc D1 * D2 * M ^ 3 * M ^ 4 = D1 * D2 * M ^ 7 := by ring
              _ ≤ C_coef * M ^ 3 * (D1 * D2) := hbd_M
              _ = D1 * D2 * M ^ 3 * C_coef := by ring
          exact Nat.le_of_mul_le_mul_left hM7 (mul_pos hD1D2_pos (pow_pos hM_pos 3))
        have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        have hleR : ((M : ℝ) ^ 4) ≤ (C_coef : ℝ) := by exact_mod_cast hM4_le
        have hlog := Real.log_le_log (pow_pos hM_posR 4) hleR
        rw [Real.log_pow] at hlog; norm_num at hlog
        change 4 * qLogHeight x ≤ Real.log (doubleLowConstNat W : ℝ) at hlog
        linarith
      · rw [h2P_some, rawXHeight_some_eq_qLogHeight W h₂]
        have hG2_ne : G2 ≠ 0 := by
          intro h0
          have hQ : (G2 : ℚ) = 0 := by rw [h0, Int.cast_zero]
          rw [hG2_eq] at hQ
          rcases mul_eq_zero.mp hQ with hzero | hzero
          · rcases mul_eq_zero.mp hzero with hD | hb4
            · exact (Nat.cast_ne_zero.mpr hD1_pos.ne') hD
            · exact (pow_ne_zero 4 hbQ) hb4
          · exact hg2_ne hzero
        let u := x₂.num
        let v := x₂.den
        have hv_pos : 0 < v := Nat.pos_of_ne_zero x₂.den_nz
        have hcop2 : u.natAbs.Coprime v := x₂.reduced
        let M2 := qNatHeight x₂
        have hM2_pos : 0 < M2 := qNatHeight_pos x₂
        have hcross : u * G2 = (v : ℤ) * F2 := by
          have hQ : (u : ℚ) * (G2 : ℚ) = (v : ℚ) * (F2 : ℚ) := by
            have hx2_num : (u : ℚ) = x₂ * (v : ℚ) := rat_num_eq_self_mul_den x₂
            have hFG : x₂ * (G2 : ℚ) = (F2 : ℚ) := by
              rw [hx2_eq, hF2_eq, hG2_eq]
              field_simp [hg2_ne, Nat.cast_ne_zero.mpr hD1_pos.ne', hbQ]
            calc (u : ℚ) * (G2 : ℚ) = x₂ * (v : ℚ) * (G2 : ℚ) := by rw [hx2_num]
              _ = (v : ℚ) * (x₂ * (G2 : ℚ)) := by ring
              _ = (v : ℚ) * (F2 : ℚ) := by rw [hFG]
          have hZ : ((u * G2 : ℤ) : ℚ) = (((v : ℤ) * F2 : ℤ) : ℚ) := by
            push_cast; exact hQ
          exact Int.cast_injective hZ
        have hcross_nat : u.natAbs * G2.natAbs = v * F2.natAbs := by
          have := congrArg Int.natAbs hcross
          simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
        have hv_dvd_G2 : v ∣ G2.natAbs := by
          have h1 : v ∣ v * G2.natAbs := dvd_mul_right _ _
          have h2 : v ∣ u.natAbs * G2.natAbs := ⟨F2.natAbs, hcross_nat⟩
          have hgcd : Nat.gcd (v * G2.natAbs) (u.natAbs * G2.natAbs) = G2.natAbs := by
            rw [Nat.gcd_mul_right, hcop2.symm.gcd_eq_one, one_mul]
          rw [← hgcd]; exact Nat.dvd_gcd h1 h2
        let k := G2.natAbs / v
        have hG2_fac : G2.natAbs = k * v := by
          rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hv_dvd_G2).symm
        have hF2_fac : F2.natAbs = k * u.natAbs := by
          have hmul : v * F2.natAbs = v * (k * u.natAbs) := by
            calc v * F2.natAbs = u.natAbs * G2.natAbs := hcross_nat.symm
              _ = u.natAbs * (k * v) := by rw [hG2_fac]
              _ = v * (k * u.natAbs) := by ring
          exact mul_left_cancel₀ hv_pos.ne' hmul
        have hk_dvd_F2 : (k : ℤ) ∣ F2 := Int.ofNat_dvd_left.mpr ⟨u.natAbs, hF2_fac⟩
        have hk_dvd_G2 : (k : ℤ) ∣ G2 := Int.ofNat_dvd_left.mpr ⟨v, hG2_fac⟩
        have hk_dvd1 : k ∣ D1 * D2 * b ^ 7 := by
          have hdvdZ : (k : ℤ) ∣ A_int * F2 + B_int * G2 :=
            dvd_add (dvd_mul_of_dvd_right hk_dvd_F2 _) (dvd_mul_of_dvd_right hk_dvd_G2 _)
          rw [hBez1] at hdvdZ
          simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
            Int.ofNat_dvd_left.mp hdvdZ
        have hk_dvd2 : k ∣ D1 * D2 * a.natAbs ^ 7 := by
          have hdvdZ : (k : ℤ) ∣ C_int * F2 + D_int * G2 :=
            dvd_add (dvd_mul_of_dvd_right hk_dvd_F2 _) (dvd_mul_of_dvd_right hk_dvd_G2 _)
          rw [hBez2] at hdvdZ
          simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
            Int.ofNat_dvd_left.mp hdvdZ
        have hk_dvd : k ∣ D1 * D2 := by
          have hgcd : Nat.gcd (D1 * D2 * a.natAbs ^ 7) (D1 * D2 * b ^ 7) = D1 * D2 := by
            rw [Nat.gcd_mul_left, hcop7.gcd_eq_one, mul_one]
          rw [← hgcd]; exact Nat.dvd_gcd hk_dvd2 hk_dvd1
        have hk_le : k ≤ D1 * D2 := Nat.le_of_dvd hD1D2_pos hk_dvd
        have hF2_le : F2.natAbs ≤ (D1 * D2) * M2 :=
          hF2_fac ▸ Nat.mul_le_mul hk_le (le_max_left _ _)
        have hG2_le : G2.natAbs ≤ (D1 * D2) * M2 :=
          hG2_fac ▸ Nat.mul_le_mul hk_le (le_max_right _ _)
        have hbd_b : D1 * D2 * b ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) * M2 := by
          have h1 : D1 * D2 * b ^ 7 ≤ A_int.natAbs * F2.natAbs + B_int.natAbs * G2.natAbs := by
            have hEq : D1 * D2 * b ^ 7 = (A_int * F2 + B_int * G2).natAbs := by
              have := congrArg Int.natAbs hBez1.symm
              simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
            rw [hEq]; refine (Int.natAbs_add_le _ _).trans ?_
            rw [Int.natAbs_mul, Int.natAbs_mul]
          calc
            D1 * D2 * b ^ 7
                ≤ A_int.natAbs * F2.natAbs + B_int.natAbs * G2.natAbs := h1
            _ ≤ (polyCoefL1 D2 A 3 * M ^ 3) * ((D1 * D2) * M2) +
                    (polyCoefL1 D2 B 3 * M ^ 3) * ((D1 * D2) * M2) :=
                  Nat.add_le_add (Nat.mul_le_mul hCA hF2_le) (Nat.mul_le_mul hCB hG2_le)
            _ = (polyCoefL1 D2 A 3 + polyCoefL1 D2 B 3) * M ^ 3 * (D1 * D2) * M2 := by ring
            _ ≤ C_coef * M ^ 3 * (D1 * D2) * M2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCA_le))
        have hbd_a : D1 * D2 * a.natAbs ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) * M2 := by
          have h1 : D1 * D2 * a.natAbs ^ 7 ≤ C_int.natAbs * F2.natAbs + D_int.natAbs * G2.natAbs := by
            have hEq : D1 * D2 * a.natAbs ^ 7 = (C_int * F2 + D_int * G2).natAbs := by
              have := congrArg Int.natAbs hBez2.symm
              simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
            rw [hEq]; refine (Int.natAbs_add_le _ _).trans ?_
            rw [Int.natAbs_mul, Int.natAbs_mul]
          calc
            D1 * D2 * a.natAbs ^ 7
                ≤ C_int.natAbs * F2.natAbs + D_int.natAbs * G2.natAbs := h1
            _ ≤ (polyCoefL1 D2 C_p 3 * M ^ 3) * ((D1 * D2) * M2) +
                    (polyCoefL1 D2 D_p 3 * M ^ 3) * ((D1 * D2) * M2) :=
                  Nat.add_le_add (Nat.mul_le_mul hCC hF2_le) (Nat.mul_le_mul hCD hG2_le)
            _ = (polyCoefL1 D2 C_p 3 + polyCoefL1 D2 D_p 3) * M ^ 3 * (D1 * D2) * M2 := by ring
            _ ≤ C_coef * M ^ 3 * (D1 * D2) * M2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCC_le))
        have hbd_M : D1 * D2 * M ^ 7 ≤ C_coef * M ^ 3 * (D1 * D2) * M2 := by
          rcases le_total a.natAbs b with hab | hba
          · have hM_eq : M = b := max_eq_right hab
            conv_lhs => rw [hM_eq]
            exact hbd_b
          · have hM_eq : M = a.natAbs := max_eq_left hba
            conv_lhs => rw [hM_eq]
            exact hbd_a
        have hM4_le : M ^ 4 ≤ C_coef * M2 := by
          have hM7 : D1 * D2 * M ^ 3 * M ^ 4 ≤ D1 * D2 * M ^ 3 * (C_coef * M2) := by
            calc D1 * D2 * M ^ 3 * M ^ 4 = D1 * D2 * M ^ 7 := by ring
              _ ≤ C_coef * M ^ 3 * (D1 * D2) * M2 := hbd_M
              _ = D1 * D2 * M ^ 3 * (C_coef * M2) := by ring
          exact Nat.le_of_mul_le_mul_left hM7 (mul_pos hD1D2_pos (pow_pos hM_pos 3))
        have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        have hC_posR : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast doubleLowConstNat_pos W
        have hM2_posR : (0 : ℝ) < (M2 : ℝ) := by exact_mod_cast hM2_pos
        have hleR : ((M : ℝ) ^ 4) ≤ (C_coef : ℝ) * (M2 : ℝ) := by exact_mod_cast hM4_le
        have hlog := Real.log_le_log (pow_pos hM_posR 4) hleR
        rw [Real.log_pow, Real.log_mul hC_posR.ne' hM2_posR.ne'] at hlog
        norm_num at hlog
        change 4 * qLogHeight x ≤ Real.log (doubleLowConstNat W : ℝ) + qLogHeight x₂ at hlog
        linarith

/-- Quadratic roots height bound from cleared Vieta sum/product equations. -/
lemma vieta_quad_roots_bound (x₃ x₄ : ℚ) (U2 U1 U0 : ℤ) (hU2 : U2 ≠ 0)
    (hSum : x₃ + x₄ = (U1 : ℚ) / (U2 : ℚ))
    (hProd : x₃ * x₄ = (U0 : ℚ) / (U2 : ℚ)) :
    qNatHeight x₃ * qNatHeight x₄ ≤ 2 * max U2.natAbs (max U1.natAbs U0.natAbs) := by
  let n3 := x₃.num; let d3 := x₃.den
  let n4 := x₄.num; let d4 := x₄.den
  have hd3_pos : 0 < d3 := Nat.pos_of_ne_zero x₃.den_nz
  have hd4_pos : 0 < d4 := Nat.pos_of_ne_zero x₄.den_nz
  have hd34_pos : 0 < d3 * d4 := mul_pos hd3_pos hd4_pos
  have hcop3 : n3.natAbs.Coprime d3 := x₃.reduced
  have hcop4 : n4.natAbs.Coprime d4 := x₄.reduced
  have hU2Q : (U2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hU2
  have hEqSum : U2 * (n3 * (d4 : ℤ) + n4 * (d3 : ℤ)) = (d3 : ℤ) * (d4 : ℤ) * U1 := by
    have hQ : ((U2 * (n3 * (d4 : ℤ) + n4 * (d3 : ℤ)) : ℤ) : ℚ) =
        (((d3 : ℤ) * (d4 : ℤ) * U1 : ℤ) : ℚ) := by
      push_cast
      rw [rat_num_eq_self_mul_den x₃, rat_num_eq_self_mul_den x₄]
      have hSU : (x₃ + x₄) * (U2 : ℚ) = (U1 : ℚ) := by rw [hSum]; field_simp [hU2Q]
      calc
        (U2 : ℚ) * (x₃ * (d3 : ℚ) * (d4 : ℚ) + x₄ * (d4 : ℚ) * (d3 : ℚ))
            = (d3 : ℚ) * (d4 : ℚ) * ((x₃ + x₄) * (U2 : ℚ)) := by ring
        _ = (d3 : ℚ) * (d4 : ℚ) * (U1 : ℚ) := by rw [hSU]
    exact Int.cast_injective hQ
  have hEqProd : U2 * (n3 * n4) = (d3 : ℤ) * (d4 : ℤ) * U0 := by
    have hQ : ((U2 * (n3 * n4) : ℤ) : ℚ) = (((d3 : ℤ) * (d4 : ℤ) * U0 : ℤ) : ℚ) := by
      push_cast
      rw [rat_num_eq_self_mul_den x₃, rat_num_eq_self_mul_den x₄]
      have hPU : (x₃ * x₄) * (U2 : ℚ) = (U0 : ℚ) := by rw [hProd]; field_simp [hU2Q]
      calc
        (U2 : ℚ) * (x₃ * (d3 : ℚ) * (x₄ * (d4 : ℚ)))
            = (d3 : ℚ) * (d4 : ℚ) * ((x₃ * x₄) * (U2 : ℚ)) := by ring
        _ = (d3 : ℚ) * (d4 : ℚ) * (U0 : ℚ) := by rw [hPU]
    exact Int.cast_injective hQ
  let s1 := (n3 * (d4 : ℤ) + n4 * (d3 : ℤ)).natAbs
  let p1 := (n3 * n4).natAbs
  have hPrim : Nat.gcd (d3 * d4) (Nat.gcd s1 p1) = 1 := by
    by_contra hg_ne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne
    have hp1 : p ∣ d3 * d4 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ s1 := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hp3 : p ∣ n3.natAbs * n4.natAbs := by
      have := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      simpa [p1, Int.natAbs_mul] using this
    have hp2Z : (p : ℤ) ∣ n3 * (d4 : ℤ) + n4 * (d3 : ℤ) := Int.ofNat_dvd_left.mpr hp2
    rcases hp.dvd_mul.mp hp3 with hpn3 | hpn4
    · have hnd3 : ¬ p ∣ d3 := fun hpd3 => hp.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd hpn3 hpd3)
      have hpd4 : p ∣ d4 := (hp.dvd_mul.mp hp1).resolve_left hnd3
      have hpn3Z : (p : ℤ) ∣ n3 * (d4 : ℤ) := dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hpn3) _
      have hpn4d3Z : (p : ℤ) ∣ n4 * (d3 : ℤ) := (Int.dvd_add_right hpn3Z).mp hp2Z
      have hpn4d3 : p ∣ n4.natAbs * d3 := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using Int.ofNat_dvd_left.mp hpn4d3Z
      exact hp.not_dvd_one (hcop4.gcd_eq_one ▸
        Nat.dvd_gcd ((hp.dvd_mul.mp hpn4d3).resolve_right hnd3) hpd4)
    · have hnd4 : ¬ p ∣ d4 := fun hpd4 => hp.not_dvd_one (hcop4.gcd_eq_one ▸ Nat.dvd_gcd hpn4 hpd4)
      have hpd3 : p ∣ d3 := (hp.dvd_mul.mp hp1).resolve_right hnd4
      have hpn4Z : (p : ℤ) ∣ n4 * (d3 : ℤ) := dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr hpn4) _
      have hpn3d4Z : (p : ℤ) ∣ n3 * (d4 : ℤ) := (Int.dvd_add_left hpn4Z).mp hp2Z
      have hpn3d4 : p ∣ n3.natAbs * d4 := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using Int.ofNat_dvd_left.mp hpn3d4Z
      exact hp.not_dvd_one (hcop3.gcd_eq_one ▸
        Nat.dvd_gcd ((hp.dvd_mul.mp hpn3d4).resolve_right hnd4) hpd3)
  have hdvd_U2 : d3 * d4 ∣ U2.natAbs := by
    have hd1 : d3 * d4 ∣ U2.natAbs * (d3 * d4) := dvd_mul_left _ _
    have hd2 : d3 * d4 ∣ U2.natAbs * s1 := by
      have hnat : U2.natAbs * s1 = d3 * d4 * U1.natAbs := by
        have := congrArg Int.natAbs hEqSum
        simpa [s1, Int.natAbs_mul, Int.natAbs_natCast] using this
      rw [hnat]; exact dvd_mul_right _ _
    have hd3 : d3 * d4 ∣ U2.natAbs * p1 := by
      have hnat : U2.natAbs * p1 = d3 * d4 * U0.natAbs := by
        have := congrArg Int.natAbs hEqProd
        simpa [p1, Int.natAbs_mul, Int.natAbs_natCast] using this
      rw [hnat]; exact dvd_mul_right _ _
    have hgcd : Nat.gcd (U2.natAbs * (d3 * d4)) (Nat.gcd (U2.natAbs * s1) (U2.natAbs * p1)) =
        U2.natAbs := by
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hPrim, mul_one]
    rw [← hgcd]; exact Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
  obtain ⟨g, hg_eq⟩ := hdvd_U2
  have hU2_pos : 0 < U2.natAbs := Int.natAbs_pos.mpr hU2
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp at hg_eq; omega
    · exact hg
  have hs1_eq : g * s1 = U1.natAbs := by
    have hnat : U2.natAbs * s1 = d3 * d4 * U1.natAbs := by
      have := congrArg Int.natAbs hEqSum
      simpa [s1, Int.natAbs_mul, Int.natAbs_natCast] using this
    rw [hg_eq] at hnat
    exact mul_left_cancel₀ hd34_pos.ne' (by calc d3 * d4 * (g * s1) = d3 * d4 * g * s1 := by ring
      _ = d3 * d4 * U1.natAbs := hnat)
  have hp1_eq : g * p1 = U0.natAbs := by
    have hnat : U2.natAbs * p1 = d3 * d4 * U0.natAbs := by
      have := congrArg Int.natAbs hEqProd
      simpa [p1, Int.natAbs_mul, Int.natAbs_natCast] using this
    rw [hg_eq] at hnat
    exact mul_left_cancel₀ hd34_pos.ne' (by calc d3 * d4 * (g * p1) = d3 * d4 * g * p1 := by ring
      _ = d3 * d4 * U0.natAbs := hnat)
  let MU := max U2.natAbs (max U1.natAbs U0.natAbs)
  have hMU_pos : 0 < MU := lt_of_lt_of_le hU2_pos (le_max_left _ _)
  have hd34_le : d3 * d4 ≤ MU :=
    (Nat.le_mul_of_pos_right _ hg_pos).trans (hg_eq ▸ le_max_left _ _)
  have hs1_le : s1 ≤ MU :=
    (Nat.le_mul_of_pos_left _ hg_pos).trans (hs1_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _))
  have hp1_le : p1 ≤ MU :=
    (Nat.le_mul_of_pos_left _ hg_pos).trans (hp1_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _))
  let α := n3.natAbs * d4
  let β := n4.natAbs * d3
  have hαβ_le : α * β ≤ MU * MU := by
    have hαβ_eq : α * β = p1 * (d3 * d4) := by dsimp only [α, β, p1]; rw [Int.natAbs_mul]; ring
    rw [hαβ_eq]; exact Nat.mul_le_mul hp1_le hd34_le
  have hdiffZ : ((α : ℤ) - (β : ℤ)) ≤ (s1 : ℤ) ∧ ((β : ℤ) - (α : ℤ)) ≤ (s1 : ℤ) := by
    have hα_eq : (α : ℤ) = |n3 * (d4 : ℤ)| := by
      dsimp only [α]; rw [← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
    have hβ_eq : (β : ℤ) = |n4 * (d3 : ℤ)| := by
      dsimp only [β]; rw [← Int.natCast_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
    have hs_eq : (s1 : ℤ) = |n3 * (d4 : ℤ) + n4 * (d3 : ℤ)| := Int.natCast_natAbs _
    have ha : |n3 * (d4 : ℤ)| ≤ |n3 * (d4 : ℤ) + n4 * (d3 : ℤ)| + |n4 * (d3 : ℤ)| := by
      simpa [abs_neg] using abs_add_le (n3 * (d4 : ℤ) + n4 * (d3 : ℤ)) (-(n4 * (d3 : ℤ)))
    have hb : |n4 * (d3 : ℤ)| ≤ |n3 * (d4 : ℤ) + n4 * (d3 : ℤ)| + |n3 * (d4 : ℤ)| := by
      simpa [abs_neg] using abs_add_le (n3 * (d4 : ℤ) + n4 * (d3 : ℤ)) (-(n3 * (d4 : ℤ)))
    rw [hα_eq, hβ_eq, hs_eq]; exact ⟨by linarith, by linarith⟩
  have hαβ_diff : ((α : ℤ) - (β : ℤ)) ≤ (MU : ℤ) ∧ ((β : ℤ) - (α : ℤ)) ≤ (MU : ℤ) := by
    have hs1Z : (s1 : ℤ) ≤ (MU : ℤ) := by exact_mod_cast hs1_le
    exact ⟨hdiffZ.1.trans hs1Z, hdiffZ.2.trans hs1Z⟩
  have hα_le : α ≤ 2 * MU := by
    by_contra hlt; push_neg at hlt
    have hαZ : 2 * (MU : ℤ) < (α : ℤ) := by exact_mod_cast hlt
    have hβZ : (MU : ℤ) < (β : ℤ) := by linarith [hαβ_diff.1]
    have hMUZ : (0 : ℤ) < (MU : ℤ) := by exact_mod_cast hMU_pos
    have hprodZ : (α : ℤ) * (β : ℤ) ≤ (MU : ℤ) * (MU : ℤ) := by exact_mod_cast hαβ_le
    nlinarith
  have hβ_le : β ≤ 2 * MU := by
    by_contra hlt; push_neg at hlt
    have hβZ : 2 * (MU : ℤ) < (β : ℤ) := by exact_mod_cast hlt
    have hαZ : (MU : ℤ) < (α : ℤ) := by linarith [hαβ_diff.2]
    have hMUZ : (0 : ℤ) < (MU : ℤ) := by exact_mod_cast hMU_pos
    have hprodZ : (α : ℤ) * (β : ℤ) ≤ (MU : ℤ) * (MU : ℤ) := by exact_mod_cast hαβ_le
    nlinarith
  dsimp only [qNatHeight]
  rcases le_total n3.natAbs d3 with hn3 | hn3 <;> rcases le_total n4.natAbs d4 with hn4 | hn4
  · rw [max_eq_right hn3, max_eq_right hn4]; exact hd34_le.trans (by omega)
  · rw [max_eq_right hn3, max_eq_left hn4, mul_comm]; exact hβ_le
  · rw [max_eq_left hn3, max_eq_right hn4]; exact hα_le
  · rw [max_eq_left hn3, max_eq_left hn4, ← Int.natAbs_mul]; exact hp1_le.trans (by omega)

def vietaDenom (W : WeierstrassCurve ℚ) : ℕ :=
  W.b₂.den * W.b₄.den * W.b₆.den * W.b₈.den

lemma vietaDenom_pos (W : WeierstrassCurve ℚ) : 0 < vietaDenom W := by
  dsimp only [vietaDenom]
  exact mul_pos (mul_pos (mul_pos (Nat.pos_of_ne_zero W.b₂.den_nz)
    (Nat.pos_of_ne_zero W.b₄.den_nz)) (Nat.pos_of_ne_zero W.b₆.den_nz))
    (Nat.pos_of_ne_zero W.b₈.den_nz)

def vietaConstNat (W : WeierstrassCurve ℚ) : ℕ :=
  let D := vietaDenom W
  let b2z := scaledInt D W.b₂
  let b4z := scaledInt D W.b₄
  let b6z := scaledInt D W.b₆
  let b8z := scaledInt D W.b₈
  2 * (4 * D + b2z.natAbs + 2 * b4z.natAbs + 2 * b6z.natAbs + b8z.natAbs + 1)

lemma vietaConstNat_pos (W : WeierstrassCurve ℚ) : 0 < vietaConstNat W := by
  dsimp only [vietaConstNat]; omega

/-- Universal positive bound on the doubling height defect `|h(2P) - 4h(P)| ≤ C_double(W)`. -/
noncomputable def doubleBoundConst (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℝ :=
  max (Real.log (doubleHeightConst W : ℝ)) (Real.log (doubleLowConstNat W : ℝ)) + 1

theorem doubleBoundConst_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 ≤ doubleBoundConst W := by
  dsimp only [doubleBoundConst]
  have h1 : (1 : ℝ) ≤ (doubleHeightConst W : ℝ) := by
    exact_mod_cast (show 1 ≤ doubleHeightConst W by dsimp [doubleHeightConst]; omega)
  linarith [Real.log_nonneg h1, le_max_left (Real.log (doubleHeightConst W : ℝ))
    (Real.log (doubleLowConstNat W : ℝ))]

noncomputable def parallelogramUpperConst (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℝ :=
  max (Real.log (vietaConstNat W : ℝ)) (doubleBoundConst W) + 1

lemma parallelogramUpperConst_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 ≤ parallelogramUpperConst W := by
  dsimp only [parallelogramUpperConst]
  linarith [doubleBoundConst_pos W,
    le_max_right (Real.log (vietaConstNat W : ℝ)) (doubleBoundConst W)]

theorem rawXHeight_double_abs (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : RationalPoints W) :
    |rawXHeight W ((2 : ℕ) • P) - 4 * rawXHeight W P| ≤ doubleBoundConst W := by
  have hUp := rawXHeight_double_upper_bound W P
  have hLow := rawXHeight_double_lower_bound W P
  rw [abs_le]; dsimp only [doubleBoundConst]
  constructor
  · linarith [le_max_right (Real.log (doubleHeightConst W : ℝ)) (Real.log (doubleLowConstNat W : ℝ))]
  · linarith [le_max_left (Real.log (doubleHeightConst W : ℝ)) (Real.log (doubleLowConstNat W : ℝ))]

theorem rawXHeight_parallelogram_upper (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : RationalPoints W) :
    rawXHeight W (P + Q) + rawXHeight W (P - Q) ≤
      2 * rawXHeight W P + 2 * rawXHeight W Q + parallelogramUpperConst W := by
  have hC_ge : doubleBoundConst W ≤ parallelogramUpperConst W := by
    dsimp only [parallelogramUpperConst]
    linarith [le_max_right (Real.log (vietaConstNat W : ℝ)) (doubleBoundConst W)]
  have hV_ge : Real.log (vietaConstNat W : ℝ) ≤ parallelogramUpperConst W := by
    dsimp only [parallelogramUpperConst]
    linarith [le_max_left (Real.log (vietaConstNat W : ℝ)) (doubleBoundConst W)]
  have hPU := parallelogramUpperConst_nonneg W
  cases P with
  | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : RationalPoints W) = 0 from rfl,
        zero_add, zero_sub, rawXHeight_neg, rawXHeight_zero_eq W]
      linarith
  | @some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
          rw [show (WeierstrassCurve.Affine.Point.zero : RationalPoints W) = 0 from rfl,
            add_zero, sub_zero, rawXHeight_zero_eq W]
          linarith
      | @some x₂ y₂ h₂ =>
          by_cases hPQ : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) =
              WeierstrassCurve.Affine.Point.some h₂
          · rw [← hPQ, ← two_nsmul, sub_self, rawXHeight_zero_eq W]
            have hUp := (abs_le.mp (rawXHeight_double_abs W
              (WeierstrassCurve.Affine.Point.some h₁))).2
            linarith
          · by_cases hPnegQ : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) =
                -WeierstrassCurve.Affine.Point.some h₂
            · have hQ : (WeierstrassCurve.Affine.Point.some h₂ : RationalPoints W) =
                  -(WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) := by
                rw [hPnegQ, neg_neg]
              have h1 : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) +
                  WeierstrassCurve.Affine.Point.some h₂ = 0 := by rw [hPnegQ, neg_add_cancel]
              have h2 : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) -
                  WeierstrassCurve.Affine.Point.some h₂ =
                  (2 : ℕ) • (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W) := by
                rw [hQ, sub_neg_eq_add, two_nsmul]
              rw [h1, h2, rawXHeight_zero_eq W]
              have hNegQ : rawXHeight W (WeierstrassCurve.Affine.Point.some h₂) =
                  rawXHeight W (WeierstrassCurve.Affine.Point.some h₁) := by
                rw [hQ, rawXHeight_neg]
              have hUp := (abs_le.mp (rawXHeight_double_abs W
                (WeierstrassCurve.Affine.Point.some h₁))).2
              linarith
            · obtain ⟨hxne, x₃, y₃, h₃, x₄, y₄, h₄, hAdd, hSub, hSum, hProd⟩ :=
                vieta_sum_prod_formulas W h₁ h₂ hPQ hPnegQ
              rw [hAdd, hSub, rawXHeight_some_eq_qLogHeight W h₃,
                rawXHeight_some_eq_qLogHeight W h₄,
                rawXHeight_some_eq_qLogHeight W h₁,
                rawXHeight_some_eq_qLogHeight W h₂]
              let D := vietaDenom W
              have hD_pos : 0 < D := vietaDenom_pos W
              have hD_neQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
              have hd2 : W.b₂.den ∣ D := ⟨W.b₄.den * W.b₆.den * W.b₈.den, by dsimp [D, vietaDenom]; ring⟩
              have hd4 : W.b₄.den ∣ D := ⟨W.b₂.den * W.b₆.den * W.b₈.den, by dsimp [D, vietaDenom]; ring⟩
              have hd6 : W.b₆.den ∣ D := ⟨W.b₂.den * W.b₄.den * W.b₈.den, by dsimp [D, vietaDenom]; ring⟩
              have hd8 : W.b₈.den ∣ D := ⟨W.b₂.den * W.b₄.den * W.b₆.den, by dsimp [D, vietaDenom]; ring⟩
              let b2z := scaledInt D W.b₂; let b4z := scaledInt D W.b₄
              let b6z := scaledInt D W.b₆; let b8z := scaledInt D W.b₈
              have hb2 : (b2z : ℚ) = (D : ℚ) * W.b₂ := scaledInt_cast_eq D W.b₂ hd2
              have hb4 : (b4z : ℚ) = (D : ℚ) * W.b₄ := scaledInt_cast_eq D W.b₄ hd4
              have hb6 : (b6z : ℚ) = (D : ℚ) * W.b₆ := scaledInt_cast_eq D W.b₆ hd6
              have hb8 : (b8z : ℚ) = (D : ℚ) * W.b₈ := scaledInt_cast_eq D W.b₈ hd8
              let n1 := x₁.num; let d1 := x₁.den
              let n2 := x₂.num; let d2 := x₂.den
              have hd1_neQ : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₁.den_nz
              have hd2_neQ : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
              have hx1_div : x₁ = (n1 : ℚ) / (d1 : ℚ) := (Rat.num_div_den x₁).symm
              have hx2_div : x₂ = (n2 : ℚ) / (d2 : ℚ) := (Rat.num_div_den x₂).symm
              let U2 : ℤ := (D : ℤ) * (n1 * (d2 : ℤ) - n2 * (d1 : ℤ)) ^ 2
              let U1 : ℤ := 2 * (D : ℤ) * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * n1 * n2 +
                b2z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ) +
                b4z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ) +
                b6z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2
              let U0 : ℤ := (D : ℤ) * n1 ^ 2 * n2 ^ 2 -
                b4z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ) -
                b6z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ) -
                b8z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2
              have hU2_cast : (U2 : ℚ) = (D : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 * (x₁ - x₂) ^ 2 := by
                dsimp only [U2]; rw [hx1_div, hx2_div]; push_cast
                field_simp [hd1_neQ, hd2_neQ]
              have hU1_cast : (U1 : ℚ) = (D : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 *
                  (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) := by
                dsimp only [U1]; push_cast; rw [hb2, hb4, hb6, hx1_div, hx2_div]
                field_simp [hd1_neQ, hd2_neQ]
              have hU0_cast : (U0 : ℚ) = (D : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 *
                  (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) := by
                dsimp only [U0]; push_cast; rw [hb4, hb6, hb8, hx1_div, hx2_div]
                field_simp [hd1_neQ, hd2_neQ]
              have hU2_ne : U2 ≠ 0 := by
                intro h0
                have hQ : (U2 : ℚ) = 0 := by rw [h0, Int.cast_zero]
                rw [hU2_cast] at hQ
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero hD_neQ (pow_ne_zero 2 hd1_neQ))
                  (pow_ne_zero 2 hd2_neQ)) (pow_ne_zero 2 (sub_ne_zero.mpr hxne)) hQ
              have hU2Q_ne : (U2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hU2_ne
              have hSum_div : x₃ + x₄ = (U1 : ℚ) / (U2 : ℚ) := by
                rw [eq_div_iff hU2Q_ne, hU2_cast, hU1_cast]
                linear_combination (D : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 * hSum
              have hProd_div : x₃ * x₄ = (U0 : ℚ) / (U2 : ℚ) := by
                rw [eq_div_iff hU2Q_ne, hU2_cast, hU0_cast]
                linear_combination (D : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 * hProd
              have hVieta := vieta_quad_roots_bound x₃ x₄ U2 U1 U0 hU2_ne hSum_div hProd_div
              let H1 := qNatHeight x₁; let H2 := qNatHeight x₂
              have hn1 : n1.natAbs ≤ H1 := le_max_left _ _
              have hd1_le : d1 ≤ H1 := le_max_right _ _
              have hn2 : n2.natAbs ≤ H2 := le_max_left _ _
              have hd2_le : d2 ≤ H2 := le_max_right _ _
              have hcross_le : (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)).natAbs ≤ 2 * H1 * H2 := by
                refine (Int.natAbs_add_le _ _).trans ?_
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
                calc n1.natAbs * d2 + n2.natAbs * d1 ≤ H1 * H2 + H2 * H1 :=
                      Nat.add_le_add (Nat.mul_le_mul hn1 hd2_le) (Nat.mul_le_mul hn2 hd1_le)
                  _ = 2 * H1 * H2 := by ring
              have hcross_sub_le : (n1 * (d2 : ℤ) - n2 * (d1 : ℤ)).natAbs ≤ 2 * H1 * H2 := by
                refine (Int.natAbs_sub_le _ _).trans ?_
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
                calc n1.natAbs * d2 + n2.natAbs * d1 ≤ H1 * H2 + H2 * H1 :=
                      Nat.add_le_add (Nat.mul_le_mul hn1 hd2_le) (Nat.mul_le_mul hn2 hd1_le)
                  _ = 2 * H1 * H2 := by ring
              have hU2_le : U2.natAbs ≤ 4 * D * H1 ^ 2 * H2 ^ 2 := by
                dsimp only [U2]; rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
                calc D * (n1 * (d2 : ℤ) - n2 * (d1 : ℤ)).natAbs ^ 2 ≤ D * (2 * H1 * H2) ^ 2 :=
                      Nat.mul_le_mul_left D (Nat.pow_le_pow_left hcross_sub_le 2)
                  _ = 4 * D * H1 ^ 2 * H2 ^ 2 := by ring
              have ht1_U1 : (2 * (D : ℤ) * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * n1 * n2).natAbs ≤
                  4 * D * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
                have h2 : (2 : ℤ).natAbs = 2 := rfl; rw [h2]
                calc 2 * D * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)).natAbs * n1.natAbs * n2.natAbs
                      ≤ 2 * D * (2 * H1 * H2) * H1 * H2 :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcross_le) hn1) hn2
                  _ = 4 * D * H1 ^ 2 * H2 ^ 2 := by ring
              have ht2_U1 : (b2z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ)).natAbs ≤
                  b2z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
                  Int.natAbs_natCast, Int.natAbs_natCast]
                calc b2z.natAbs * n1.natAbs * d1 * n2.natAbs * d2 ≤ b2z.natAbs * H1 * H1 * H2 * H2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                        (Nat.mul_le_mul_left _ hn1) hd1_le) hn2) hd2_le
                  _ = b2z.natAbs * H1 ^ 2 * H2 ^ 2 := by ring
              have ht3_U1 : (b4z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ)).natAbs ≤
                  2 * b4z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
                calc b4z.natAbs * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)).natAbs * d1 * d2
                      ≤ b4z.natAbs * (2 * H1 * H2) * H1 * H2 :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcross_le) hd1_le) hd2_le
                  _ = 2 * b4z.natAbs * H1 ^ 2 * H2 ^ 2 := by ring
              have ht4_U1 : (b6z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2).natAbs ≤
                  b6z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
                  Int.natAbs_natCast, Int.natAbs_natCast]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd1_le 2))
                  (Nat.pow_le_pow_left hd2_le 2)
              have hU1_le : U1.natAbs ≤ (4 * D + b2z.natAbs + 2 * b4z.natAbs + b6z.natAbs) *
                  H1 ^ 2 * H2 ^ 2 := by
                have hsum : U1.natAbs ≤
                    (2 * (D : ℤ) * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * n1 * n2).natAbs +
                    (b2z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ)).natAbs +
                    (b4z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ)).natAbs +
                    (b6z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2).natAbs := by
                  dsimp only [U1]
                  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right
                    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right
                      (Int.natAbs_add_le _ _) _)) _)
                calc U1.natAbs ≤ _ := hsum
                  _ ≤ 4 * D * H1 ^ 2 * H2 ^ 2 + b2z.natAbs * H1 ^ 2 * H2 ^ 2 +
                        2 * b4z.natAbs * H1 ^ 2 * H2 ^ 2 + b6z.natAbs * H1 ^ 2 * H2 ^ 2 :=
                      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1_U1 ht2_U1) ht3_U1) ht4_U1
                  _ = (4 * D + b2z.natAbs + 2 * b4z.natAbs + b6z.natAbs) * H1 ^ 2 * H2 ^ 2 := by ring
              have ht1_U0 : ((D : ℤ) * n1 ^ 2 * n2 ^ 2).natAbs ≤ D * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hn1 2))
                  (Nat.pow_le_pow_left hn2 2)
              have ht2_U0 : (b4z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ)).natAbs ≤
                  b4z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
                  Int.natAbs_natCast, Int.natAbs_natCast]
                calc b4z.natAbs * n1.natAbs * d1 * n2.natAbs * d2 ≤ b4z.natAbs * H1 * H1 * H2 * H2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                        (Nat.mul_le_mul_left _ hn1) hd1_le) hn2) hd2_le
                  _ = b4z.natAbs * H1 ^ 2 * H2 ^ 2 := by ring
              have ht3_U0 : (b6z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ)).natAbs ≤
                  2 * b6z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
                calc b6z.natAbs * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)).natAbs * d1 * d2
                      ≤ b6z.natAbs * (2 * H1 * H2) * H1 * H2 :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcross_le) hd1_le) hd2_le
                  _ = 2 * b6z.natAbs * H1 ^ 2 * H2 ^ 2 := by ring
              have ht4_U0 : (b8z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2).natAbs ≤
                  b8z.natAbs * H1 ^ 2 * H2 ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
                  Int.natAbs_natCast, Int.natAbs_natCast]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd1_le 2))
                  (Nat.pow_le_pow_left hd2_le 2)
              have hU0_le : U0.natAbs ≤ (D + b4z.natAbs + 2 * b6z.natAbs + b8z.natAbs) *
                  H1 ^ 2 * H2 ^ 2 := by
                have hsum : U0.natAbs ≤
                    ((D : ℤ) * n1 ^ 2 * n2 ^ 2).natAbs +
                    (b4z * n1 * (d1 : ℤ) * n2 * (d2 : ℤ)).natAbs +
                    (b6z * (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) * (d1 : ℤ) * (d2 : ℤ)).natAbs +
                    (b8z * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2).natAbs := by
                  dsimp only [U0]
                  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right
                    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right
                      (Int.natAbs_sub_le _ _) _)) _)
                calc U0.natAbs ≤ _ := hsum
                  _ ≤ D * H1 ^ 2 * H2 ^ 2 + b4z.natAbs * H1 ^ 2 * H2 ^ 2 +
                        2 * b6z.natAbs * H1 ^ 2 * H2 ^ 2 + b8z.natAbs * H1 ^ 2 * H2 ^ 2 :=
                      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1_U0 ht2_U0) ht3_U0) ht4_U0
                  _ = (D + b4z.natAbs + 2 * b6z.natAbs + b8z.natAbs) * H1 ^ 2 * H2 ^ 2 := by ring
              let Scoef := 4 * D + b2z.natAbs + 2 * b4z.natAbs + 2 * b6z.natAbs + b8z.natAbs + 1
              have hU2_le' : U2.natAbs ≤ Scoef * H1 ^ 2 * H2 ^ 2 :=
                hU2_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [Scoef]; omega)))
              have hU1_le' : U1.natAbs ≤ Scoef * H1 ^ 2 * H2 ^ 2 :=
                hU1_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [Scoef]; omega)))
              have hU0_le' : U0.natAbs ≤ Scoef * H1 ^ 2 * H2 ^ 2 :=
                hU0_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [Scoef]; omega)))
              have hNat : qNatHeight x₃ * qNatHeight x₄ ≤ vietaConstNat W * H1 ^ 2 * H2 ^ 2 := by
                have hmax : max U2.natAbs (max U1.natAbs U0.natAbs) ≤ Scoef * H1 ^ 2 * H2 ^ 2 :=
                  max_le hU2_le' (max_le hU1_le' hU0_le')
                calc qNatHeight x₃ * qNatHeight x₄
                      ≤ 2 * max U2.natAbs (max U1.natAbs U0.natAbs) := hVieta
                  _ ≤ 2 * (Scoef * H1 ^ 2 * H2 ^ 2) := Nat.mul_le_mul_left 2 hmax
                  _ = vietaConstNat W * H1 ^ 2 * H2 ^ 2 := by
                        dsimp only [vietaConstNat, Scoef, D, b2z, b4z, b6z, b8z]; ring
              have h3_pos : (0 : ℝ) < (qNatHeight x₃ : ℝ) := by exact_mod_cast qNatHeight_pos x₃
              have h4_pos : (0 : ℝ) < (qNatHeight x₄ : ℝ) := by exact_mod_cast qNatHeight_pos x₄
              have h1_pos : (0 : ℝ) < (H1 : ℝ) := by exact_mod_cast qNatHeight_pos x₁
              have h2_pos : (0 : ℝ) < (H2 : ℝ) := by exact_mod_cast qNatHeight_pos x₂
              have hK_pos : (0 : ℝ) < (vietaConstNat W : ℝ) := by exact_mod_cast vietaConstNat_pos W
              have hleR : (qNatHeight x₃ : ℝ) * (qNatHeight x₄ : ℝ) ≤
                  (vietaConstNat W : ℝ) * (H1 : ℝ) ^ 2 * (H2 : ℝ) ^ 2 := by exact_mod_cast hNat
              have hlog := Real.log_le_log (mul_pos h3_pos h4_pos) hleR
              rw [Real.log_mul h3_pos.ne' h4_pos.ne',
                Real.log_mul (mul_pos hK_pos (pow_pos h1_pos 2)).ne' (pow_pos h2_pos 2).ne',
                Real.log_mul hK_pos.ne' (pow_pos h1_pos 2).ne',
                Real.log_pow, Real.log_pow] at hlog
              norm_num at hlog
              dsimp only [qLogHeight, H1, H2] at hlog ⊢
              linarith

/-- Universal positive bound on the parallelogram height defect on `W`. -/
noncomputable def parallelogramBoundConst (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℝ :=
  parallelogramUpperConst W + 2 * doubleBoundConst W

theorem parallelogramBoundConst_pos (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    0 ≤ parallelogramBoundConst W := by
  dsimp only [parallelogramBoundConst]
  linarith [parallelogramUpperConst_nonneg W, doubleBoundConst_pos W]

/-- Symmetrized naive height quadratic estimate constructed unconditionally for **every** `W / ℚ`. -/
noncomputable def unconditionalNaiveHeightEstimate (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    NaiveHeightQuadEstimate W where
  h := symNaiveHeight W
  h_zero := symNaiveHeight_zero W
  h_neg := symNaiveHeight_neg W
  h_nonneg := symNaiveHeight_nonneg W
  doublingBound := doubleBoundConst W
  doublingBound_nonneg := doubleBoundConst_pos W
  doubling_diff P := by
    have hneg_eq : ∀ X : RationalPoints W,
        symNaiveHeight W X = rawXHeight W X := fun X => by
      unfold symNaiveHeight; rw [rawXHeight_neg]; ring
    rw [hneg_eq ((2 : ℕ) • P), hneg_eq P]
    exact rawXHeight_double_abs W P
  parallelogramBound := parallelogramBoundConst W
  parallelogramBound_nonneg := parallelogramBoundConst_pos W
  parallelogram_diff P Q := by
    have hneg_eq : ∀ X : RationalPoints W,
        symNaiveHeight W X = rawXHeight W X := fun X => by
      unfold symNaiveHeight; rw [rawXHeight_neg]; ring
    rw [hneg_eq (P + Q), hneg_eq (P - Q), hneg_eq P, hneg_eq Q]
    have hUp := rawXHeight_parallelogram_upper W P Q
    have hCov := rawXHeight_parallelogram_upper W (P + Q) (P - Q)
    have hSumEq : (P + Q) + (P - Q) = (2 : ℕ) • P := by rw [two_nsmul]; abel
    have hDiffEq : (P + Q) - (P - Q) = (2 : ℕ) • Q := by rw [two_nsmul]; abel
    rw [hSumEq, hDiffEq] at hCov
    have h2P := (abs_le.mp (rawXHeight_double_abs W P)).1
    have h2Q := (abs_le.mp (rawXHeight_double_abs W Q)).1
    have hPU := parallelogramUpperConst_nonneg W
    have hDB := doubleBoundConst_pos W
    dsimp only [parallelogramBoundConst]
    rw [abs_le]; constructor <;> linarith

/-- Unconditional Néron–Tate canonical height on **every** elliptic curve `W : WeierstrassCurve ℚ`. -/
noncomputable def unconditionalCanonicalHeight (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) : ℝ :=
  (unconditionalNaiveHeightEstimate W).canonicalHeight P

/-- Unconditional bilinear Néron–Tate height pairing on **every** elliptic curve `W : WeierstrassCurve ℚ`. -/
noncomputable def unconditionalNTPairing (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : RationalPoints W) : ℝ :=
  (unconditionalNaiveHeightEstimate W).ntPairing P Q

theorem unconditionalNTPairing_symm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : RationalPoints W) :
    unconditionalNTPairing W P Q = unconditionalNTPairing W Q P :=
  (unconditionalNaiveHeightEstimate W).ntPairing_symm P Q

theorem unconditionalNTPairing_add_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q R : RationalPoints W) :
    unconditionalNTPairing W (P + Q) R =
      unconditionalNTPairing W P R + unconditionalNTPairing W Q R :=
  (unconditionalNaiveHeightEstimate W).ntPairing_add_left P Q R

theorem unconditionalNTPairing_neg_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P Q : RationalPoints W) :
    unconditionalNTPairing W (-P) Q = -unconditionalNTPairing W P Q :=
  (unconditionalNaiveHeightEstimate W).ntPairing_neg_left P Q

theorem unconditionalNTPairing_torsion_left (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) (hP : P ∈ ellipticTorsionSubgroup W) (Q : RationalPoints W) :
    unconditionalNTPairing W P Q = 0 :=
  (unconditionalNaiveHeightEstimate W).ntPairing_torsion_left P hP Q

theorem unconditionalCanonicalHeight_torsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) (hP : P ∈ ellipticTorsionSubgroup W) :
    unconditionalCanonicalHeight W P = 0 :=
  (unconditionalNaiveHeightEstimate W).canonicalHeight_torsion P hP


/-! ## Section 6 (Front A & B): Northcott, Torsion Finiteness, MW Descent, & `11a1` Exact Torsion -/

/-- Unconditional `NeronTateHeightData W r` for any `W / ℚ` directly from free generators,
with no `NaiveHeightQuadEstimate W` parameter. -/
noncomputable def unconditionalNeronTateHeightData
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (freeBasis : Fin r → RationalPoints W)
    (basis_generates_quotient :
      ∀ P : RationalPoints W,
        ∃ c : Fin r → ℤ,
          P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W)
    (gram_posDef :
      (Matrix.of fun i j =>
        unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef) :
    NeronTateHeightData W r :=
  (unconditionalNaiveHeightEstimate W).toNeronTateHeightData
    freeBasis basis_generates_quotient gram_posDef

/-- Unconditional `BSDResolutionClosure W` from a `PrimePowerSelmerTower`, free basis,
and arithmetic/analytic invariants, discharging both `GlobalMinimalModel` and `NaiveHeightQuadEstimate`. -/
noncomputable def unconditionalBSDResolutionClosure_of_tower
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p r : ℕ}
    (T : PrimePowerSelmerTower W p r)
    (freeBasis : Fin r → RationalPoints W)
    (basis_generates_quotient :
      ∀ P : RationalPoints W,
        ∃ c : Fin r → ℤ,
          P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W)
    (gram_posDef :
      (Matrix.of fun i j =>
        unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef)
    (periodData : RealPeriodData W)
    (shaData : ShaObstructionData W)
    (tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q)
    (torsionFinite : Finite (ellipticTorsionSubgroup W))
    (L : ℂ → ℂ) (leadingCoeff : ℂ)
    (normalForm :
      EllipticLeadingTermNormalForm W (Classical.choice (exists_globalMinimalModel W))
        L r leadingCoeff)
    (hLeading :
      leadingCoeff =
        Complex.ofReal
          ({ minimal := Classical.choice (exists_globalMinimalModel W)
             heightData :=
               unconditionalNeronTateHeightData W freeBasis basis_generates_quotient gram_posDef
             periodData := periodData
             shaData := shaData
             tamagawaData := tamagawaData
             torsionFinite := torsionFinite
             selmerData := T.toSelmerCorankBalance
             sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume) :
    Resolution.BSDResolutionClosure W :=
  T.toBSDResolutionClosure
    (Classical.choice (exists_globalMinimalModel W))
    (unconditionalNeronTateHeightData W freeBasis basis_generates_quotient gram_posDef)
    periodData shaData tamagawaData torsionFinite L leadingCoeff normalForm hLeading

/-- Northcott finiteness on `ℚ`: only finitely many rationals have `qNatHeight x ≤ B`. -/
theorem qNatHeight_finite (B : ℕ) :
    {x : ℚ | qNatHeight x ≤ B}.Finite := by
  let S : Finset ℚ :=
    (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc 1 B).image
      (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
  refine S.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_image]
  have hx_num : x.num.natAbs ≤ B := le_trans (le_max_left _ _) hx
  have hx_den : x.den ≤ B := le_trans (le_max_right _ _) hx
  have hx_den_pos : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
  have h1 : x.num ≤ (x.num.natAbs : ℤ) := Int.le_natAbs
  have h2 : -x.num ≤ (x.num.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using Int.le_natAbs (a := -x.num)
  have hx_num_lo : -(B : ℤ) ≤ x.num := by omega
  have hx_num_hi : x.num ≤ (B : ℤ) := by omega
  refine ⟨(x.num, x.den), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx_num_lo, hx_num_hi⟩,
    Finset.mem_Icc.mpr ⟨hx_den_pos, hx_den⟩⟩, Rat.num_div_den x⟩

/-- Each `x`-coordinate fiber on `W : WeierstrassCurve ℚ` has at most `2` affine points. -/
theorem weierstrass_x_fiber_finite (W : WeierstrassCurve ℚ) (x : ℚ) :
    {P : RationalPoints W | ∃ y, ∃ hns : W.toAffine.Nonsingular x y,
      P = WeierstrassCurve.Affine.Point.some (x := x) (y := y) hns}.Finite := by
  by_cases hne : ∃ y, W.toAffine.Nonsingular x y
  · obtain ⟨y₀, h₀⟩ := hne
    let P₀ : RationalPoints W := WeierstrassCurve.Affine.Point.some (x := x) (y := y₀) h₀
    refine ((Set.finite_singleton (-P₀)).insert P₀).subset ?_
    rintro P ⟨y₁, h₁, rfl⟩
    have heq₀ : y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₀).mp ((W.toAffine.nonsingular_iff x y₀).mp h₀).1
    have heq₁ : y₁ ^ 2 + W.a₁ * x * y₁ + W.a₃ * y₁ =
        x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (W.toAffine.equation_iff x y₁).mp ((W.toAffine.nonsingular_iff x y₁).mp h₁).1
    have hdiff : (y₁ - y₀) * (y₁ + y₀ + W.a₁ * x + W.a₃) = 0 := by
      calc
        (y₁ - y₀) * (y₁ + y₀ + W.a₁ * x + W.a₃)
            = (y₁ ^ 2 + W.a₁ * x * y₁ + W.a₃ * y₁) -
                (y₀ ^ 2 + W.a₁ * x * y₀ + W.a₃ * y₀) := by ring
        _ = 0 := by rw [heq₁, heq₀, sub_self]
    rcases mul_eq_zero.mp hdiff with hy | hy
    · left
      have hy_eq : y₁ = y₀ := sub_eq_zero.mp hy
      subst hy_eq; rfl
    · right
      have hy_neg : y₁ = W.toAffine.negY x y₀ := by
        dsimp only [WeierstrassCurve.Affine.negY]; linarith
      subst hy_neg; dsimp only [P₀]
      rw [Set.mem_singleton_iff, WeierstrassCurve.Affine.Point.neg_some]
  · push_neg at hne
    convert Set.finite_empty
    ext P
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hns, _⟩
    exact hne y hns

/-- Northcott finiteness for `rawXHeight W` on every `W : WeierstrassCurve ℚ`. -/
theorem rawXHeight_finite (W : WeierstrassCurve ℚ) (C : ℝ) :
    {P : RationalPoints W | rawXHeight W P ≤ C}.Finite := by
  let B : ℕ := Nat.ceil (Real.exp C)
  have hQ : {x : ℚ | qNatHeight x ≤ B}.Finite := qNatHeight_finite B
  have hFib : (⋃ x ∈ {x : ℚ | qNatHeight x ≤ B},
      {P : RationalPoints W | ∃ y, ∃ hns : W.toAffine.Nonsingular x y,
        P = WeierstrassCurve.Affine.Point.some (x := x) (y := y) hns}).Finite :=
    hQ.biUnion fun x _ => weierstrass_x_fiber_finite W x
  refine (hFib.insert (0 : RationalPoints W)).subset ?_
  intro P hP
  cases P with
  | zero =>
      left; rfl
  | @some x y hns =>
      right
      rw [Set.mem_iUnion₂]
      refine ⟨x, ?_, y, hns, rfl⟩
      change rawXHeight W (WeierstrassCurve.Affine.Point.some hns) ≤ C at hP
      change qNatHeight x ≤ B
      rw [rawXHeight_some_eq_qLogHeight W hns] at hP
      dsimp only [qLogHeight] at hP
      have hM_pos : (0 : ℝ) < (qNatHeight x : ℝ) := by exact_mod_cast qNatHeight_pos x
      have hexp : (qNatHeight x : ℝ) ≤ Real.exp C := by
        calc (qNatHeight x : ℝ) = Real.exp (Real.log (qNatHeight x : ℝ)) :=
              (Real.exp_log hM_pos).symm
          _ ≤ Real.exp C := Real.exp_le_exp.mpr hP
      exact Nat.cast_le.mp (hexp.trans (Nat.le_ceil (Real.exp C)))

/-- Uniform discrepancy between `unconditionalCanonicalHeight` and `rawXHeight`. -/
theorem unconditionalCanonicalHeight_abs_sub_le (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    |unconditionalCanonicalHeight W P - rawXHeight W P| ≤ doubleBoundConst W / 3 := by
  let E := unconditionalNaiveHeightEstimate W
  have hEh : E.h P = rawXHeight W P := by
    dsimp only [E, unconditionalNaiveHeightEstimate]
    unfold symNaiveHeight
    rw [rawXHeight_neg]
    ring
  have hdiff : unconditionalCanonicalHeight W P - rawXHeight W P =
      ∑' k : ℕ, E.tateTerm P k := by
    dsimp only [unconditionalCanonicalHeight]
    change E.canonicalHeight P - rawXHeight W P = _
    unfold NaiveHeightQuadEstimate.canonicalHeight
    rw [hEh]
    ring
  rw [hdiff]
  have hTend : Filter.Tendsto (fun N : ℕ => |∑ k ∈ Finset.range N, E.tateTerm P k|)
      Filter.atTop (nhds |∑' k : ℕ, E.tateTerm P k|) :=
    continuous_abs.continuousAt.tendsto.comp (E.tateTerm_summable P).hasSum.tendsto_sum_nat
  refine le_of_tendsto hTend (Filter.Eventually.of_forall fun N => ?_)
  have hgeom : ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hdiv : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ N) := by ring
    have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
    rw [hdiv]
    linarith
  have hDB : 0 ≤ E.doublingBound := E.doublingBound_nonneg
  calc
    |∑ k ∈ Finset.range N, E.tateTerm P k|
        ≤ ∑ k ∈ Finset.range N, |E.tateTerm P k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (E.doublingBound / 4) * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => by
            simpa [Real.norm_eq_abs] using E.tateTerm_norm_le P k
    _ = (E.doublingBound / 4) * ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k := by
          rw [Finset.mul_sum]
    _ ≤ (E.doublingBound / 4) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hgeom (by linarith)
    _ = doubleBoundConst W / 3 := by
          dsimp only [E, unconditionalNaiveHeightEstimate]
          ring

/-- Northcott finiteness for `unconditionalCanonicalHeight W` on every `W : WeierstrassCurve ℚ`. -/
theorem unconditionalCanonicalHeight_northcott (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : ℝ) :
    {P : RationalPoints W | unconditionalCanonicalHeight W P ≤ C}.Finite := by
  refine (rawXHeight_finite W (C + doubleBoundConst W / 3)).subset fun P hP => ?_
  have habs := (abs_le.mp (unconditionalCanonicalHeight_abs_sub_le W P)).1
  change rawXHeight W P ≤ C + doubleBoundConst W / 3
  change unconditionalCanonicalHeight W P ≤ C at hP
  linarith

/-- Unconditional finiteness of `E(ℚ)_tors` for **every** elliptic curve `W : WeierstrassCurve ℚ`. -/
theorem ellipticTorsionSubgroup_finite (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Finite (ellipticTorsionSubgroup W) := by
  have hfin : {P : RationalPoints W | unconditionalCanonicalHeight W P ≤ 0}.Finite :=
    unconditionalCanonicalHeight_northcott W 0
  letI : Finite {P : RationalPoints W | unconditionalCanonicalHeight W P ≤ 0} := hfin.to_subtype
  refine Finite.of_injective
    (fun P : ellipticTorsionSubgroup W =>
      (⟨P.1, le_of_eq (unconditionalCanonicalHeight_torsion W P.1 P.2)⟩ :
        {P : RationalPoints W | unconditionalCanonicalHeight W P ≤ 0})) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

instance instFiniteEllipticTorsionSubgroup (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Finite (ellipticTorsionSubgroup W) :=
  ellipticTorsionSubgroup_finite W

/-- Strong Mordell–Weil Descent: finiteness of `E(ℚ) / 2 E(ℚ)` together with
`unconditionalNaiveHeightEstimate W` forces `RationalPoints W` to be finitely generated. -/
theorem mordellWeil_fg_of_weak (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1)) :
    AddGroup.FG (RationalPoints W) := by
  letI : Fintype (E_mod_pn W 2 1) := Fintype.ofFinite _
  let H := (mulByNatHom (RationalPoints W) (2 ^ 1)).range
  let rep : E_mod_pn W 2 1 → RationalPoints W := fun q => Quotient.out q
  let M : ℝ := ∑ q : E_mod_pn W 2 1, unconditionalCanonicalHeight W (rep q)
  let S_gen : Set (RationalPoints W) :=
    Set.range rep ∪ {R : RationalPoints W | unconditionalCanonicalHeight W R ≤ M + 1}
  have hS_fin : S_gen.Finite :=
    (Set.finite_range rep).union (unconditionalCanonicalHeight_northcott W (M + 1))
  have hGen : ∀ n : ℕ, ∀ P : RationalPoints W,
      Nat.floor (2 * unconditionalCanonicalHeight W P) ≤ n →
      P ∈ AddSubgroup.closure S_gen := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn
      by_cases hle : unconditionalCanonicalHeight W P ≤ M + 1
      · exact AddSubgroup.subset_closure (Or.inr hle)
      · push_neg at hle
        let q : E_mod_pn W 2 1 := QuotientAddGroup.mk P
        have hq : (QuotientAddGroup.mk (rep q) : E_mod_pn W 2 1) = QuotientAddGroup.mk P :=
          Quotient.out_eq q
        have hmem : -rep q + P ∈ H := QuotientAddGroup.eq.mp hq
        have hmem' : P - rep q ∈ H := by simpa only [neg_add_eq_sub] using hmem
        obtain ⟨P₁, hP₁⟩ := hmem'
        have h2P₁ : P - rep q = (2 : ℕ) • P₁ := by
          change (mulByNatHom (RationalPoints W) (2 ^ 1)) P₁ = P - rep q at hP₁
          simpa [mulByNatHom] using hP₁.symm
        let E := unconditionalNaiveHeightEstimate W
        have hPar := E.canonicalHeight_parallelogram P (rep q)
        have h2eq : E.canonicalHeight ((2 : ℕ) • P₁) = 4 * E.canonicalHeight P₁ :=
          E.canonicalHeight_two_smul P₁
        have hPosSum : 0 ≤ E.canonicalHeight (P + rep q) :=
          E.canonicalHeight_nonneg (P + rep q)
        have hRep_le : E.canonicalHeight (rep q) ≤ M := by
          dsimp only [M]
          exact Finset.single_le_sum (fun r _ => E.canonicalHeight_nonneg (rep r)) (Finset.mem_univ q)
        have h4 : 4 * E.canonicalHeight P₁ ≤ 2 * E.canonicalHeight P + 2 * M := by
          rw [← h2eq, ← h2P₁]
          linarith
        have hP₁_nonneg : 0 ≤ E.canonicalHeight P₁ := E.canonicalHeight_nonneg P₁
        have hStrict : 2 * unconditionalCanonicalHeight W P₁ + 1 <
            2 * unconditionalCanonicalHeight W P := by
          change 2 * E.canonicalHeight P₁ + 1 < 2 * E.canonicalHeight P
          change M + 1 < E.canonicalHeight P at hle
          linarith
        have hP₁_nonneg' : 0 ≤ 2 * unconditionalCanonicalHeight W P₁ :=
          mul_nonneg (by norm_num) hP₁_nonneg
        have hFloor_lt : Nat.floor (2 * unconditionalCanonicalHeight W P₁) < n := by
          have h1 : Nat.floor (2 * unconditionalCanonicalHeight W P₁) + 1 =
              Nat.floor (2 * unconditionalCanonicalHeight W P₁ + 1) := by
            rw [Nat.floor_add_one hP₁_nonneg']
          have h2 : Nat.floor (2 * unconditionalCanonicalHeight W P₁ + 1) ≤
              Nat.floor (2 * unconditionalCanonicalHeight W P) :=
            Nat.floor_mono hStrict.le
          omega
        have hP₁_mem : P₁ ∈ AddSubgroup.closure S_gen := ih _ hFloor_lt P₁ le_rfl
        have hRep_mem : rep q ∈ AddSubgroup.closure S_gen :=
          AddSubgroup.subset_closure (Or.inl ⟨q, rfl⟩)
        have hP_eq : P = rep q + (2 : ℕ) • P₁ := by
          rw [← h2P₁]; abel
        rw [hP_eq]
        exact AddSubgroup.add_mem _ hRep_mem (AddSubgroup.nsmul_mem _ hP₁_mem 2)
  exact AddGroup.fg_iff.mpr ⟨S_gen, eq_top_iff.mpr fun P _ => hGen _ P le_rfl, hS_fin⟩

/-! ### Section 6B (Front A): Unconditional `ellipticTorsionOrder W11a1 = 5` & Wiring -/

private lemma W11a1_den_cube_eq_sq {x y : ℚ}
    (hns : W11a1.toAffine.Nonsingular x y) :
    x.den ^ 3 = y.den ^ 2 := by
  have heq : y ^ 2 + y = x ^ 3 - x ^ 2 := by
    have h := (W11a1.toAffine.equation_iff x y).mp ((W11a1.toAffine.nonsingular_iff x y).mp hns).1
    simp only [W11a1] at h
    linear_combination h
  let a := x.num; let b := x.den
  let u := y.num; let v := y.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hZ : (b : ℤ) ^ 3 * (u ^ 2 + u * (v : ℤ)) =
      (v : ℤ) ^ 2 * (a ^ 3 - a ^ 2 * (b : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hx : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
    have hy : y = (u : ℚ) / (v : ℚ) := (Rat.num_div_den y).symm
    rw [hx, hy] at heq
    calc
      (b : ℚ) ^ 3 * ((u : ℚ) ^ 2 + (u : ℚ) * (v : ℚ))
          = (((u : ℚ) / (v : ℚ)) ^ 2 + (u : ℚ) / (v : ℚ)) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
              first | (field_simp [hv_ne]; done) | (field_simp [hv_ne]; ring)
      _ = (((a : ℚ) / (b : ℚ)) ^ 3 - ((a : ℚ) / (b : ℚ)) ^ 2) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
            rw [heq]
      _ = (v : ℚ) ^ 2 * ((a : ℚ) ^ 3 - (a : ℚ) ^ 2 * (b : ℚ)) := by
            first | (field_simp [hb_ne]; done) | (field_simp [hb_ne]; ring)
  have hNat : b ^ 3 * (u ^ 2 + u * (v : ℤ)).natAbs =
      v ^ 2 * (a ^ 3 - a ^ 2 * (b : ℤ)).natAbs := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hcop_y : Nat.Coprime (u ^ 2 + u * (v : ℤ)).natAbs (v ^ 2) := by
    by_contra hc
    obtain ⟨p, hp, hpd1, hpd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpv : p ∣ v := hp.dvd_of_dvd_pow hpd2
    have hpuZ : (p : ℤ) ∣ u ^ 2 := by
      have h1 : (p : ℤ) ∣ u ^ 2 + u * (v : ℤ) := Int.ofNat_dvd_left.mpr hpd1
      have h2 : (p : ℤ) ∣ u * (v : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hpv) u
      exact (Int.dvd_add_left h2).mp h1
    have hpu : p ∣ u.natAbs := by
      have : p ∣ u.natAbs ^ 2 := by
        simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hpuZ
      exact hp.dvd_of_dvd_pow this
    exact hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
  have hcop_x : Nat.Coprime (a ^ 3 - a ^ 2 * (b : ℤ)).natAbs (b ^ 3) := by
    by_contra hc
    obtain ⟨p, hp, hpd1, hpd2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpb : p ∣ b := hp.dvd_of_dvd_pow hpd2
    have hpaZ : (p : ℤ) ∣ a ^ 3 := by
      have h1 : (p : ℤ) ∣ a ^ 3 - a ^ 2 * (b : ℤ) := Int.ofNat_dvd_left.mpr hpd1
      have h2 : (p : ℤ) ∣ a ^ 2 * (b : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr hpb) _
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      exact ⟨k1 + k2, by linarith⟩
    have hpa : p ∣ a.natAbs := by
      have : p ∣ a.natAbs ^ 3 := by
        simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hpaZ
      exact hp.dvd_of_dvd_pow this
    exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have hdvd1 : b ^ 3 ∣ v ^ 2 :=
    hcop_x.symm.dvd_of_dvd_mul_left ⟨(u ^ 2 + u * (v : ℤ)).natAbs, by linarith⟩
  have hdvd2 : v ^ 2 ∣ b ^ 3 :=
    hcop_y.symm.dvd_of_dvd_mul_left ⟨(a ^ 3 - a ^ 2 * (b : ℤ)).natAbs, by linarith⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma four_dvd_of_two_dvd_cube_eq_sq {b v : ℕ}
    (h2b : 2 ∣ b) (hEq : b ^ 3 = v ^ 2) : 4 ∣ b := by
  by_contra h4
  obtain ⟨m, rfl⟩ := h2b
  have hm : ¬ 2 ∣ m := fun hm => h4 (by obtain ⟨k, rfl⟩ := hm; exact ⟨k, by ring⟩)
  have h2v2 : 2 ∣ v ^ 2 := ⟨4 * m ^ 3, by linarith⟩
  obtain ⟨w, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h2v2
  have hw2 : w ^ 2 = 2 * m ^ 3 := by linarith
  have h2w2 : 2 ∣ w ^ 2 := ⟨m ^ 3, hw2⟩
  obtain ⟨z, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h2w2
  have hm3 : m ^ 3 = 2 * z ^ 2 := by linarith
  have h2m3 : 2 ∣ m ^ 3 := ⟨z ^ 2, hm3⟩
  exact hm (Nat.prime_two.dvd_of_dvd_pow h2m3)

private lemma W11a1_two_pow_double_step {x y : ℚ}
    (hns : W11a1.toAffine.Nonsingular x y) {k : ℕ} (hk : 1 ≤ k) (h2k : 2 ^ k ∣ x.den) :
    ∃ x₂ y₂, ∃ h₂ : W11a1.toAffine.Nonsingular x₂ y₂,
      ((2 : ℕ) • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1)) =
        WeierstrassCurve.Affine.Point.some h₂ ∧
      2 ^ (k + 2) ∣ x₂.den := by
  let a := x.num; let b := x.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have h2b : 2 ∣ b := (by simpa using Nat.pow_dvd_pow 2 hk : 2 ∣ 2 ^ k).trans h2k
  have h4b : 4 ∣ b := four_dvd_of_two_dvd_cube_eq_sq h2b (W11a1_den_cube_eq_sq hns)
  have ha_odd : ¬ 2 ∣ a.natAbs := fun ha =>
    Nat.prime_two.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha h2b)
  have ha_oddZ : ¬ (2 : ℤ) ∣ a := fun h => ha_odd (Int.ofNat_dvd_left.mp h)
  have ha2 : (a : ZMod 2) = 1 := by
    have hne : (a : ZMod 2) ≠ 0 := fun h0 => ha_oddZ ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h0)
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a : ZMod 2) with h | h
    · exact absurd h hne
    · exact h
  have hb2 : (b : ZMod 2) = 0 := by
    obtain ⟨m, hm⟩ := h2b
    rw [hm]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  let F : ℤ := a ^ 4 - 2 * a * (b : ℤ) ^ 3 + (b : ℤ) ^ 4
  let Gs : ℤ := 4 * a ^ 3 - 4 * a ^ 2 * (b : ℤ) + (b : ℤ) ^ 3
  obtain ⟨b', hb'⟩ := h4b
  let m : ℤ := a ^ 3 - 4 * a ^ 2 * (b' : ℤ) + 16 * (b' : ℤ) ^ 3
  have hGs_eq : Gs = 4 * m := by
    dsimp only [Gs, m]
    have hbZ : (b : ℤ) = 4 * (b' : ℤ) := by exact_mod_cast hb'
    rw [hbZ]; ring
  have hm2 : (m : ZMod 2) = 1 := by
    dsimp only [m]; push_cast; rw [ha2]
    rw [show (4 : ZMod 2) = 0 from rfl, show (16 : ZMod 2) = 0 from rfl]
    ring
  have hm_ne : m ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hm2; exact (by decide : (0 : ZMod 2) ≠ 1) hm2
  have hGs_ne : Gs ≠ 0 := by rw [hGs_eq]; exact mul_ne_zero (by norm_num) hm_ne
  have hF2 : (F : ZMod 2) = 1 := by
    dsimp only [F]; push_cast; rw [ha2, hb2, show (2 : ZMod 2) = 0 from rfl]; ring
  have hF_odd : ¬ 2 ∣ F.natAbs := by
    intro h2F
    have h0 : (F : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd F 2).mpr (Int.ofNat_dvd_left.mpr h2F)
    rw [hF2] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
  have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
  have hf_eval : (f2Poly W11a1).eval x = (F : ℚ) / (b : ℚ) ^ 4 := by
    dsimp only [f2Poly, F, W11a1, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hx_eq]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    push_cast
    first | (field_simp [hb_ne]; done) | (field_simp [hb_ne]; ring)
  have hg_eval : (g2Poly W11a1).eval x = (Gs : ℚ) / (b : ℚ) ^ 3 := by
    dsimp only [g2Poly, Gs, W11a1, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    rw [hx_eq]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    push_cast
    first | (field_simp [hb_ne]; done) | (field_simp [hb_ne]; ring)
  have hg_ne : (g2Poly W11a1).eval x ≠ 0 := by
    rw [hg_eval]
    exact div_ne_zero (Int.cast_ne_zero.mpr hGs_ne) (pow_ne_zero 3 hb_ne)
  rcases double_x_coord_cases W11a1 hns with ⟨_, h0⟩ | ⟨x₂, y₂, h₂, h2P, _, hx2_eq⟩
  · exact absurd h0 hg_ne
  · refine ⟨x₂, y₂, h₂, h2P, ?_⟩
    have hx2_frac : x₂ = (F : ℚ) / (((b : ℤ) * Gs : ℤ) : ℚ) := by
      rw [hx2_eq, hf_eval, hg_eval]
      push_cast
      first | (field_simp [hb_ne, Int.cast_ne_zero.mpr hGs_ne]; done) |
        (field_simp [hb_ne, Int.cast_ne_zero.mpr hGs_ne]; ring)
    have hx2_num : (x₂.num : ℚ) / (x₂.den : ℚ) = (F : ℚ) / (((b : ℤ) * Gs : ℤ) : ℚ) := by
      rw [Rat.num_div_den x₂, hx2_frac]
    have hden_ne : (((b : ℤ) * Gs : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero (Int.ofNat_ne_zero.mpr x.den_nz) hGs_ne)
    have hcrossZ : x₂.num * ((b : ℤ) * Gs) = (x₂.den : ℤ) * F := by
      have h1 := (div_eq_div_iff (Nat.cast_ne_zero.mpr x₂.den_nz) hden_ne).mp hx2_num
      apply Int.cast_injective (α := ℚ)
      push_cast at h1 ⊢
      linarith
    have hcrossNat : x₂.num.natAbs * (b * Gs.natAbs) = x₂.den * F.natAbs := by
      have := congrArg Int.natAbs hcrossZ
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have h4Gs : 4 ∣ Gs.natAbs :=
      ⟨m.natAbs, by rw [hGs_eq, Int.natAbs_mul]; rfl⟩
    have hdvd_lhs : 2 ^ (k + 2) ∣ b * Gs.natAbs := by
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact Nat.mul_dvd_mul h2k h4Gs
    have hdvd_prod : 2 ^ (k + 2) ∣ x₂.den * F.natAbs :=
      hcrossNat ▸ dvd_mul_of_dvd_right hdvd_lhs _
    have hcop : Nat.Coprime (2 ^ (k + 2)) F.natAbs :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hF_odd).pow_left (k + 2)
    exact hcop.dvd_of_dvd_mul_right hdvd_prod

/-- Every torsion point on `W11a1` is `2`-adically integral (`2 ∤ x.den` and `2 ∤ y.den`). -/
theorem W11a1_torsion_two_integral
    {x y : ℚ} (hns : W11a1.toAffine.Nonsingular x y)
    (htor : (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) ∈
      ellipticTorsionSubgroup W11a1) :
    ¬ 2 ∣ x.den ∧ ¬ 2 ∣ y.den := by
  have hnot_x : ¬ 2 ∣ x.den := by
    intro h2x
    have hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) :=
      (AddCommGroup.mem_torsion _ _).mp htor
    let m : ℕ := addOrderOf (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1)
    have hm_pos : 0 < m := addOrderOf_pos_iff.mpr hfin
    have hm_zero : m • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) = 0 :=
      addOrderOf_nsmul_eq_zero _
    have hpow : ∀ j : ℕ, ∃ xj yj, ∃ hj : W11a1.toAffine.Nonsingular xj yj,
        ((2 ^ j) • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1)) =
          WeierstrassCurve.Affine.Point.some hj ∧
        2 ^ (1 + 2 * j) ∣ xj.den := by
      intro j
      induction j with
      | zero => exact ⟨x, y, hns, by simp, by simpa using h2x⟩
      | succ j ih =>
          obtain ⟨xj, yj, hj, heq_j, hdvd_j⟩ := ih
          obtain ⟨xj1, yj1, hj1, heq_j1, hdvd_j1⟩ :=
            W11a1_two_pow_double_step hj (by omega) hdvd_j
          refine ⟨xj1, yj1, hj1, ?_, ?_⟩
          · rw [show 2 ^ (j + 1) = 2 ^ j * 2 by ring, mul_nsmul, heq_j, heq_j1]
          · simpa [Nat.add_assoc, Nat.mul_add] using hdvd_j1
    let maxDen : ℕ := (Finset.range m).sup (fun r =>
      match r • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) with
      | .zero => 0
      | .some (x := xr) _ => xr.den)
    obtain ⟨xj, yj, hj, heq_j, hdvd_j⟩ := hpow maxDen
    let r := (2 ^ maxDen) % m
    have hr_lt : r < m := Nat.mod_lt _ hm_pos
    have hr_eq : r • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) =
        WeierstrassCurve.Affine.Point.some hj := by
      have hdiv : 2 ^ maxDen = m * (2 ^ maxDen / m) + r := (Nat.div_add_mod _ _).symm
      rw [← heq_j, hdiv, add_nsmul, mul_nsmul, hm_zero, nsmul_zero, zero_add]
    have hle_sup : xj.den ≤ maxDen := by
      have hmem := Finset.le_sup (f := fun r =>
        match r • (WeierstrassCurve.Affine.Point.some hns : RationalPoints W11a1) with
        | .zero => 0
        | .some (x := xr) _ => xr.den) (Finset.mem_range.mpr hr_lt)
      dsimp only at hmem
      rw [hr_eq] at hmem
      exact hmem
    have hle_pow : 2 ^ (1 + 2 * maxDen) ≤ xj.den :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero xj.den_nz) hdvd_j
    have hlt_pow : 1 + 2 * maxDen < 2 ^ (1 + 2 * maxDen) := Nat.lt_two_pow_self
    omega
  refine ⟨hnot_x, fun h2y => hnot_x ?_⟩
  have h2x3 : 2 ∣ x.den ^ 3 := by
    rw [W11a1_den_cube_eq_sq hns]
    exact dvd_pow h2y (by norm_num)
  exact Nat.prime_two.dvd_of_dvd_pow h2x3

private lemma W11a1_mod2_nonsingular (x y : ZMod 2)
    (heq : y ^ 2 + y = x ^ 3 - x ^ 2) :
    (W11a1_int.map (Int.castRingHom (ZMod 2))).toAffine.Nonsingular x y := by
  rw [W11a1_nonsingular_mod_iff]
  simp only [isW11a1PointMod, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨heq, Or.inr ((by decide : ∀ z : ZMod 2, 2 * z + 1 ≠ 0) y)⟩

private noncomputable def W11a1_red2_pt (P : RationalPoints W11a1) :
    P ∈ ellipticTorsionSubgroup W11a1 →
    (W11a1_int.map (Int.castRingHom (ZMod 2))).toAffine.Point :=
  match P with
  | .zero => fun _ => .zero
  | .some (x := x) (y := y) hns => fun htor =>
      have h2int := W11a1_torsion_two_integral hns htor
      have hx_odd : ¬ (2 : ℤ) ∣ (x.den : ℤ) := fun h => h2int.1 (Int.ofNat_dvd_left.mp h)
      have hy_odd : ¬ (2 : ℤ) ∣ (y.den : ℤ) := fun h => h2int.2 (Int.ofNat_dvd_left.mp h)
      have hdx2 : ((x.den : ℤ) : ZMod 2) = 1 := by
        have hne : ((x.den : ℤ) : ZMod 2) ≠ 0 :=
          fun h0 => hx_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ((x.den : ℤ) : ZMod 2) with h | h
        · exact absurd h hne
        · exact h
      have hdy2 : ((y.den : ℤ) : ZMod 2) = 1 := by
        have hne : ((y.den : ℤ) : ZMod 2) ≠ 0 :=
          fun h0 => hy_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ((y.den : ℤ) : ZMod 2) with h | h
        · exact absurd h hne
        · exact h
      have heq : y ^ 2 + y = x ^ 3 - x ^ 2 := by
        have h := (W11a1.toAffine.equation_iff x y).mp ((W11a1.toAffine.nonsingular_iff x y).mp hns).1
        simp only [W11a1] at h
        linear_combination h
      have hZ : (x.den : ℤ) ^ 3 * (y.num ^ 2 + y.num * (y.den : ℤ)) =
          (y.den : ℤ) ^ 2 * (x.num ^ 3 - x.num ^ 2 * (x.den : ℤ)) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
        have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
        rw [hx, hy] at heq
        have hxb : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hyb : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
        calc
          (x.den : ℚ) ^ 3 * ((y.num : ℚ) ^ 2 + (y.num : ℚ) * (y.den : ℚ))
              = ((y.num / y.den) ^ 2 + y.num / y.den) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by
                  first | (field_simp [hyb]; done) | (field_simp [hyb]; ring)
          _ = ((x.num / x.den) ^ 3 - (x.num / x.den) ^ 2) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by
                  rw [heq]
          _ = (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 3 - (x.num : ℚ) ^ 2 * (x.den : ℚ)) := by
                  first | (field_simp [hxb]; done) | (field_simp [hxb]; ring)
      have heq_mod2 : (y.num : ZMod 2) ^ 2 + (y.num : ZMod 2) =
          (x.num : ZMod 2) ^ 3 - (x.num : ZMod 2) ^ 2 := by
        have hM := congrArg (Int.castRingHom (ZMod 2)) hZ
        simp only [map_mul, map_pow, map_add, map_sub, Int.coe_castRingHom] at hM
        rw [hdx2, hdy2] at hM
        simpa using hM
      WeierstrassCurve.Affine.Point.some (W11a1_mod2_nonsingular _ _ heq_mod2)

private noncomputable def W11a1_red2
    (P : ellipticTorsionSubgroup W11a1) :
    (W11a1_int.map (Int.castRingHom (ZMod 2))).toAffine.Point :=
  W11a1_red2_pt P.1 P.2

private lemma W11a1_red2_injective : Function.Injective W11a1_red2 := by
  intro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
  cases P₁ with
  | zero =>
      cases P₂ with
      | zero => rfl
      | @some x₂ y₂ h₂ =>
          exfalso
          dsimp only [W11a1_red2, W11a1_red2_pt] at hEq
          cases hEq
  | @some x₁ y₁ h₁ =>
      cases P₂ with
      | zero =>
          exfalso
          dsimp only [W11a1_red2, W11a1_red2_pt] at hEq
          cases hEq
      | @some x₂ y₂ h₂ =>
          have hred_eq : (x₁.num : ZMod 2) = (x₂.num : ZMod 2) ∧
              (y₁.num : ZMod 2) = (y₂.num : ZMod 2) := by
            dsimp only [W11a1_red2, W11a1_red2_pt] at hEq
            exact WeierstrassCurve.Affine.Point.some.inj hEq
          by_cases h12 : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W11a1) =
              WeierstrassCurve.Affine.Point.some h₂
          · exact Subtype.ext h12
          · exfalso
            have h21 := W11a1_torsion_two_integral h₁ hP₁
            have h22 := W11a1_torsion_two_integral h₂ hP₂
            have hneg : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W11a1) ≠
                -WeierstrassCurve.Affine.Point.some h₂ := by
              intro hneg
              rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
              obtain ⟨_, hy_eq⟩ := WeierstrassCurve.Affine.Point.some.inj hneg
              dsimp only [WeierstrassCurve.Affine.negY, W11a1] at hy_eq
              have hZ : y₁.num * (y₂.den : ℤ) + y₂.num * (y₁.den : ℤ) +
                  (y₁.den : ℤ) * (y₂.den : ℤ) = 0 := by
                apply Int.cast_injective (α := ℚ)
                push_cast
                have hy1 : (y₁.num : ℚ) = y₁ * (y₁.den : ℚ) := rat_num_eq_self_mul_den y₁
                have hy2 : (y₂.num : ℚ) = y₂ * (y₂.den : ℚ) := rat_num_eq_self_mul_den y₂
                rw [hy1, hy2, hy_eq]; ring
              have hz2Z : ∀ d : ℕ, ¬ 2 ∣ d → ((d : ℤ) : ZMod 2) = 1 := by
                intro d hd
                have hdZ : ¬ (2 : ℤ) ∣ (d : ℤ) := fun h => hd (Int.ofNat_dvd_left.mp h)
                have hne : ((d : ℤ) : ZMod 2) ≠ 0 :=
                  fun h0 => hdZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
                rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ((d : ℤ) : ZMod 2) with h | h
                · exact absurd h hne
                · exact h
              have hM := congrArg (Int.castRingHom (ZMod 2)) hZ
              simp only [map_add, map_mul, map_zero, Int.coe_castRingHom] at hM
              rw [hz2Z y₁.den h21.2, hz2Z y₂.den h22.2, hred_eq.2] at hM
              have hM' : (2 : ZMod 2) * (y₂.num : ZMod 2) + 1 = 0 := by
                calc (2 : ZMod 2) * (y₂.num : ZMod 2) + 1
                    = (y₂.num : ZMod 2) * 1 + (y₂.num : ZMod 2) * 1 + 1 * 1 := by ring
                  _ = 0 := hM
              rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add] at hM'
              exact (by decide : (1 : ZMod 2) ≠ 0) hM'
            have hxne : x₁ ≠ x₂ := (vieta_sum_prod_formulas W11a1 h₁ h₂ h12 hneg).1
            cases hSub : (WeierstrassCurve.Affine.Point.some h₁ : RationalPoints W11a1) -
                WeierstrassCurve.Affine.Point.some h₂ with
            | zero =>
                exfalso
                rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
                  WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hSub
                cases hSub
            | @some x₄ y₄ h₄ =>
                have hSub_tor : (WeierstrassCurve.Affine.Point.some h₄ : RationalPoints W11a1) ∈
                    ellipticTorsionSubgroup W11a1 := by
                  rw [← hSub]
                  exact (ellipticTorsionSubgroup W11a1).sub_mem hP₁ hP₂
                have h4_odd : ¬ 2 ∣ x₄.den := (W11a1_torsion_two_integral h₄ hSub_tor).1
                have hSub_eq := hSub
                rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
                  WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hSub_eq
                obtain ⟨hx4, -⟩ := WeierstrassCurve.Affine.Point.some.inj hSub_eq
                have hx4_form : x₄ = ((y₁ + y₂ + 1) / (x₁ - x₂)) ^ 2 + 1 - x₁ - x₂ := by
                  rw [← hx4]
                  dsimp only [WeierstrassCurve.Affine.addX]
                  rw [WeierstrassCurve.Affine.slope, if_neg hxne]
                  dsimp only [WeierstrassCurve.Affine.negY, W11a1]
                  ring
                let n1 := x₁.num; let d1 := x₁.den
                let u1 := y₁.num; let v1 := y₁.den
                let n2 := x₂.num; let d2 := x₂.den
                let u2 := y₂.num; let v2 := y₂.den
                let N : ℤ := (u1 * (v2 : ℤ) + u2 * (v1 : ℤ) + (v1 : ℤ) * (v2 : ℤ)) *
                  (d1 : ℤ) * (d2 : ℤ)
                let D : ℤ := (v1 : ℤ) * (v2 : ℤ) * (n1 * (d2 : ℤ) - n2 * (d1 : ℤ))
                have hz2 : ∀ d : ℕ, ¬ 2 ∣ d → (d : ZMod 2) = 1 := by
                  intro d hd
                  have hdZ : ¬ (2 : ℤ) ∣ (d : ℤ) := fun h => hd (Int.ofNat_dvd_left.mp h)
                  have hne : ((d : ℤ) : ZMod 2) ≠ 0 :=
                    fun h0 => hdZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
                  rw [Int.cast_natCast] at hne
                  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (d : ZMod 2) with h | h
                  · exact absurd h hne
                  · exact h
                have hd12 : (d1 : ZMod 2) = 1 := hz2 d1 h21.1
                have hv12 : (v1 : ZMod 2) = 1 := hz2 v1 h21.2
                have hd22 : (d2 : ZMod 2) = 1 := hz2 d2 h22.1
                have hv22 : (v2 : ZMod 2) = 1 := hz2 v2 h22.2
                have hx1_m : x₁ * (d1 : ℚ) = (n1 : ℚ) := (rat_num_eq_self_mul_den x₁).symm
                have hx2_m : x₂ * (d2 : ℚ) = (n2 : ℚ) := (rat_num_eq_self_mul_den x₂).symm
                have hy1_m : y₁ * (v1 : ℚ) = (u1 : ℚ) := (rat_num_eq_self_mul_den y₁).symm
                have hy2_m : y₂ * (v2 : ℚ) = (u2 : ℚ) := (rat_num_eq_self_mul_den y₂).symm
                have hD_ne : D ≠ 0 := by
                  intro h0
                  have hQ : (D : ℚ) = 0 := by rw [h0, Int.cast_zero]
                  dsimp only [D] at hQ
                  push_cast at hQ
                  have hv1Q : (v1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₁.den_nz
                  have hv2Q : (v2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₂.den_nz
                  have hd1Q : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₁.den_nz
                  have hd2Q : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
                  have hnd0 : (n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ) = 0 :=
                    (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero hv1Q hv2Q)
                  have hsub : (x₁ - x₂) * ((d1 : ℚ) * (d2 : ℚ)) = 0 := by
                    calc (x₁ - x₂) * ((d1 : ℚ) * (d2 : ℚ))
                        = x₁ * (d1 : ℚ) * (d2 : ℚ) - x₂ * (d2 : ℚ) * (d1 : ℚ) := by ring
                      _ = (n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ) := by rw [hx1_m, hx2_m]
                      _ = 0 := hnd0
                  exact hxne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (mul_ne_zero hd1Q hd2Q)))
                have hD2 : (D : ZMod 2) = 0 := by
                  dsimp only [D]; push_cast
                  rw [hv12, hv22, hd12, hd22, hred_eq.1]
                  ring
                have h2D : 2 ∣ D.natAbs :=
                  Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd D 2).mp hD2)
                have hN2 : (N : ZMod 2) = 1 := by
                  dsimp only [N]; push_cast
                  rw [hv12, hv22, hd12, hd22, hred_eq.2]
                  calc
                    ((u2 : ZMod 2) * 1 + (u2 : ZMod 2) * 1 + 1 * 1) * 1 * 1
                        = (2 : ZMod 2) * (u2 : ZMod 2) + 1 := by ring
                    _ = 1 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
                let N4 : ℤ := N ^ 2 * (d1 : ℤ) * (d2 : ℤ) +
                  D ^ 2 * ((d1 : ℤ) * (d2 : ℤ) - n1 * (d2 : ℤ) - n2 * (d1 : ℤ))
                let D4 : ℤ := D ^ 2 * (d1 : ℤ) * (d2 : ℤ)
                have hN4_2 : (N4 : ZMod 2) = 1 := by
                  dsimp only [N4]; push_cast
                  rw [hN2, hD2, hd12, hd22]; ring
                have hN4_odd : ¬ 2 ∣ N4.natAbs := by
                  intro h2
                  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N4 2).mpr (Int.ofNat_dvd_left.mpr h2)
                  rw [hN4_2] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
                have hD4_ne : D4 ≠ 0 := by
                  dsimp only [D4]
                  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD_ne)
                    (Int.ofNat_ne_zero.mpr x₁.den_nz)) (Int.ofNat_ne_zero.mpr x₂.den_nz)
                have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
                have hdxQ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
                have hs_eq : (y₁ + y₂ + 1) / (x₁ - x₂) = (N : ℚ) / (D : ℚ) := by
                  rw [div_eq_div_iff hdxQ hDQ]
                  dsimp only [N, D]
                  push_cast
                  calc
                    (y₁ + y₂ + 1) * ((v1 : ℚ) * (v2 : ℚ) * ((n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ)))
                        = (y₁ * (v1 : ℚ) * (v2 : ℚ) + y₂ * (v2 : ℚ) * (v1 : ℚ) + (v1 : ℚ) * (v2 : ℚ)) *
                            ((n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ)) := by ring
                    _ = ((u1 : ℚ) * (v2 : ℚ) + (u2 : ℚ) * (v1 : ℚ) + (v1 : ℚ) * (v2 : ℚ)) *
                            (x₁ * (d1 : ℚ) * (d2 : ℚ) - x₂ * (d2 : ℚ) * (d1 : ℚ)) := by
                          rw [hy1_m, hy2_m, hx1_m, hx2_m]
                    _ = ((u1 : ℚ) * (v2 : ℚ) + (u2 : ℚ) * (v1 : ℚ) + (v1 : ℚ) * (v2 : ℚ)) *
                            (d1 : ℚ) * (d2 : ℚ) * (x₁ - x₂) := by ring
                have hDQ2 : (D : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hDQ
                have hD4Q : (D4 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD4_ne
                have hx4_frac : x₄ = (N4 : ℚ) / (D4 : ℚ) := by
                  rw [hx4_form, hs_eq, eq_div_iff hD4Q, div_pow]
                  have hD4_val : (D4 : ℚ) = (D : ℚ) ^ 2 * (d1 : ℚ) * (d2 : ℚ) := by
                    dsimp only [D4]; push_cast; rfl
                  have hN4_val : (N4 : ℚ) = (N : ℚ) ^ 2 * (d1 : ℚ) * (d2 : ℚ) +
                      (D : ℚ) ^ 2 * ((d1 : ℚ) * (d2 : ℚ) - (n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ)) := by
                    dsimp only [N4]; push_cast; rfl
                  rw [hD4_val, hN4_val]
                  calc
                    ((N : ℚ) ^ 2 / (D : ℚ) ^ 2 + 1 - x₁ - x₂) * ((D : ℚ) ^ 2 * (d1 : ℚ) * (d2 : ℚ))
                        = ((N : ℚ) ^ 2 / (D : ℚ) ^ 2 * (D : ℚ) ^ 2) * (d1 : ℚ) * (d2 : ℚ) +
                            (D : ℚ) ^ 2 * ((d1 : ℚ) * (d2 : ℚ) - (x₁ * (d1 : ℚ)) * (d2 : ℚ) -
                              (x₂ * (d2 : ℚ)) * (d1 : ℚ)) := by ring
                    _ = (N : ℚ) ^ 2 * (d1 : ℚ) * (d2 : ℚ) +
                          (D : ℚ) ^ 2 * ((d1 : ℚ) * (d2 : ℚ) - (n1 : ℚ) * (d2 : ℚ) - (n2 : ℚ) * (d1 : ℚ)) := by
                          rw [div_mul_cancel₀ _ hDQ2, hx1_m, hx2_m]
                have hcrossZ : x₄.num * D4 = (x₄.den : ℤ) * N4 := by
                  apply Int.cast_injective (α := ℚ)
                  push_cast
                  have hx4_num : (x₄.num : ℚ) / (x₄.den : ℚ) = (N4 : ℚ) / (D4 : ℚ) := by
                    rw [Rat.num_div_den x₄, hx4_frac]
                  rw [mul_comm (x₄.den : ℚ) (N4 : ℚ)]
                  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr x₄.den_nz) hD4Q).mp hx4_num
                have hcrossNat : x₄.num.natAbs * D4.natAbs = x₄.den * N4.natAbs := by
                  have := congrArg Int.natAbs hcrossZ
                  simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
                have h2D4 : 2 ∣ D4.natAbs := by
                  dsimp only [D4]
                  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h2D (by norm_num)) _) _
                have h2prod : 2 ∣ x₄.den * N4.natAbs :=
                  hcrossNat ▸ dvd_mul_of_dvd_right h2D4 _
                exact h4_odd ((Nat.prime_two.dvd_mul.mp h2prod).resolve_right hN4_odd)

/-- Unconditional exact torsion order `|E_11a1(ℚ)_tors| = 5`, with **zero hypotheses**. -/
theorem W11a1_torsionOrder_eq_five :
    ellipticTorsionOrder W11a1 = 5 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (W11a1_int.map (Int.castRingHom (ZMod 2))).toAffine.Point :=
    Finite.of_equiv _ (W11a1ModPointsEquiv 2).symm
  have hCard2 : Nat.card (W11a1_int.map (Int.castRingHom (ZMod 2))).toAffine.Point = 5 := by
    have h := W11a1_a2
    unfold frobeniusTraceAtPrime at h
    omega
  have hLe : ellipticTorsionOrder W11a1 ≤ 5 := by
    unfold ellipticTorsionOrder
    rw [← hCard2]
    exact Nat.card_le_card_of_injective W11a1_red2 W11a1_red2_injective
  have hGe : 5 ≤ ellipticTorsionOrder W11a1 := W11a1_five_le_torsionOrder
  omega

/-- Unconditional canonical height vanishing on all 5 torsion points of `11a1`. -/
theorem W11a1_torsion_points_unconditional_height_zero :
    unconditionalCanonicalHeight W11a1 0 = 0 ∧
    unconditionalCanonicalHeight W11a1 P11a1_0_0 = 0 ∧
    unconditionalCanonicalHeight W11a1 P11a1_0_neg1 = 0 ∧
    unconditionalCanonicalHeight W11a1 P11a1_1_0 = 0 ∧
    unconditionalCanonicalHeight W11a1 P11a1_1_neg1 = 0 :=
  W11a1_torsion_points_height_zero (unconditionalNaiveHeightEstimate W11a1)

/-- Construct `ModularCuspKernel11a1` directly from the concrete `K11` eta-product,
requiring only the `LSeries` / Hasse–Weil coefficient identification. -/
noncomputable def W11a1_mkModularCuspKernel
    (dirichlet : HasseWeilDirichletData W11a1 W11a1_globalMinimal)
    (mellin_matches_LSeries :
      ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
            K11_lambda11 s =
          LSeries dirichlet.coeff s) :
    ModularCuspKernel11a1 where
  minimal := W11a1_globalMinimal
  K := K11
  K_pos := fun _ ht => K11_pos ht
  K_cont := K11_cont
  K_fricke := fun _ ht => K11_fricke ht
  decayRate := 2 * Real.pi / Real.sqrt 11
  decayRate_pos := by positivity
  K_exp_decay := K11_exp_decay
  dirichlet := dirichlet
  mellin_matches_LSeries := mellin_matches_LSeries

/-- Reduced `BSDResolutionClosure W11a1` with `minimal`, `K11`, Tamagawa,
and exact torsion order `5` all discharged unconditionally. -/
noncomputable def W11a1_bsd_closure_reduced
    (dirichlet : HasseWeilDirichletData W11a1 W11a1_globalMinimal)
    (mellin_matches_LSeries :
      ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
            K11_lambda11 s =
          LSeries dirichlet.coeff s)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (K11_L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (hTors : ∀ P : RationalPoints W11a1, P ∈ ellipticTorsionSubgroup W11a1)
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_on_globalMinimal
    (W11a1_mkModularCuspKernel dirichlet mellin_matches_LSeries)
    rfl periodData hPeriod shaData hSha
    W11a1_localTamagawa W11a1_tamagawa_11_eq_one
    (ellipticTorsionSubgroup_finite W11a1) hTors W11a1_torsionOrder_eq_five
    selmerData hShaZero


section ConstructiveHasseWeilDirichlet

private noncomputable def hwPrimePower
    (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 =>
    if hp : Nat.Prime p then
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      if p ∈ bad then
        (frobeniusTraceAtPrime M p : ℂ) - 1
      else
        (frobeniusTraceAtPrime M p : ℂ)
    else 0
  | k + 2 =>
    if hp : Nat.Prime p then
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      if p ∈ bad then
        ((frobeniusTraceAtPrime M p : ℂ) - 1) * hwPrimePower M bad p (k + 1)
      else
        (frobeniusTraceAtPrime M p : ℂ) * hwPrimePower M bad p (k + 1) -
          (p : ℂ) * hwPrimePower M bad p k
    else 0

private noncomputable def hwCoeff
    (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.factorization.support, hwPrimePower M bad p (n.factorization p)

private theorem hwCoeff_prime_pow
    (M : WeierstrassCurve ℤ) (bad : Finset ℕ)
    (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    hwCoeff M bad (p ^ k) = hwPrimePower M bad p k := by
  by_cases hk : k = 0
  · subst hk
    simp [hwCoeff, hwPrimePower]
  · have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
    have hfact : (p ^ k).factorization = Finsupp.single p k := by
      rw [Nat.factorization_pow, hp.out.factorization, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsupp : (p ^ k).factorization.support = {p} := by
      rw [hfact, Finsupp.support_single_ne_zero p hk]
    rw [hwCoeff, if_neg hpk, hsupp, Finset.prod_singleton, hfact, Finsupp.single_eq_same]

theorem hw_card_point_le (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point ≤ p ^ 2 + 1 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let W' := M.map (Int.castRingHom (ZMod p))
  let inj : W'.toAffine.Point → Option (ZMod p × ZMod p) :=
    fun P => match P with
      | .zero => none
      | .some (x := x) (y := y) _ => some (x, y)
  have hinj : Function.Injective inj := by
    intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some hQ => simp [inj] at h
    | some hP =>
      cases Q with
      | zero => simp [inj] at h
      | some hQ =>
        simp only [inj, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  calc Nat.card W'.toAffine.Point
      ≤ Nat.card (Option (ZMod p × ZMod p)) := Nat.card_le_card_of_injective inj hinj
    _ = p ^ 2 + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, ZMod.card]
        ring

theorem hw_card_point_le_two (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point ≤ 2 * p + 1 := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  let W' := M.map (Int.castRingHom (ZMod p))
  let inj : W'.toAffine.Point → Option (ZMod p × ZMod p) :=
    fun P => match P with
      | .zero => none
      | .some (x := x) (y := y) _ => some (x, y)
  have hinj : Function.Injective inj := by
    intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some hQ => simp [inj] at h
    | some hP =>
      cases Q with
      | zero => simp [inj] at h
      | some hQ =>
        simp only [inj, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
  letI : Fintype W'.toAffine.Point := Fintype.ofInjective inj hinj
  set S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy => W'.toAffine.Equation xy.1 xy.2) with hS_def
  have hS2 : S.card ≤ 2 * p := by
    have hmaps : ∀ a ∈ S, Prod.fst a ∈ (Finset.univ : Finset (ZMod p)) :=
      fun _ _ => Finset.mem_univ _
    have hfiber : ∀ b ∈ (Finset.univ : Finset (ZMod p)),
        (S.filter (fun a => Prod.fst a = b)).card ≤ 2 := by
      intro b _
      let P : Polynomial (ZMod p) := Polynomial.X ^ 2 +
        Polynomial.C (W'.a₁ * b + W'.a₃) * Polynomial.X -
        Polynomial.C (b ^ 3 + W'.a₂ * b ^ 2 + W'.a₄ * b + W'.a₆)
      have hcoeff2 : P.coeff 2 = 1 := by
        show (Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * b + W'.a₃) * Polynomial.X -
          Polynomial.C (b ^ 3 + W'.a₂ * b ^ 2 + W'.a₄ * b + W'.a₆)).coeff 2 = 1
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hPne : P ≠ 0 := by
        intro h0
        rw [h0] at hcoeff2
        simp at hcoeff2
      have hdeg : P.natDegree ≤ 2 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        have hm2 : m ≠ 2 := by omega
        have hm1 : m ≠ 1 := by omega
        have hm0 : m ≠ 0 := by omega
        show (Polynomial.X ^ 2 + Polynomial.C (W'.a₁ * b + W'.a₃) * Polynomial.X -
          Polynomial.C (b ^ 3 + W'.a₂ * b ^ 2 + W'.a₄ * b + W'.a₆)).coeff m = 0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, if_neg hm2,
          if_neg hm0, if_neg (show ¬((1 : ℕ) = m) by omega), mul_zero, add_zero, sub_zero]
      have hroots : ∀ a ∈ S.filter (fun a => Prod.fst a = b),
          Prod.snd a ∈ P.roots.toFinset := by
        intro a ha
        rw [Finset.mem_filter] at ha
        obtain ⟨haS, hab⟩ := ha
        rw [hS_def, Finset.mem_filter] at haS
        have heq : W'.toAffine.Equation a.1 a.2 := haS.2
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        dsimp only [WeierstrassCurve.toAffine] at heq
        rw [hab] at heq
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        show Polynomial.IsRoot P a.2
        rw [Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        linear_combination heq
      calc (S.filter (fun a => Prod.fst a = b)).card
          ≤ P.roots.toFinset.card := by
            refine Finset.card_le_card_of_injOn Prod.snd hroots (fun a ha c hc h => ?_)
            rw [Finset.mem_coe, Finset.mem_filter] at ha hc
            exact Prod.ext (ha.2.trans hc.2.symm) h
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ 2 := (Polynomial.card_roots' P).trans hdeg
    calc S.card ≤ 2 * (Finset.univ : Finset (ZMod p)).card :=
          Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfiber
      _ = 2 * p := by simp [ZMod.card p]
  have hmaps2 : ∀ P ∈ (Finset.univ : Finset W'.toAffine.Point),
      inj P ∈ insert none (S.image some) := by
    intro P hmem
    cases P with
    | zero => simp [inj]
    | some hP =>
      rename_i x y
      have heq : W'.toAffine.Equation x y :=
        (WeierstrassCurve.Affine.nonsingular_iff x y).mp hP |>.1
      have hmem : (x, y) ∈ S := by
        rw [hS_def, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, heq⟩
      show some (x, y) ∈ insert none (S.image some)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
  calc Nat.card W'.toAffine.Point
      = (Finset.univ : Finset W'.toAffine.Point).card := by
        rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (insert none (S.image some)).card :=
        Finset.card_le_card_of_injOn inj hmaps2 hinj.injOn
    _ ≤ 1 + S.card := by
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_image_le (f := some) (s := S)
        omega
    _ ≤ 1 + 2 * p := by omega
    _ = 2 * p + 1 := by ring

theorem hw_frobeniusTrace_norm_le (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    ‖(frobeniusTraceAtPrime M p : ℂ)‖ ≤ (p : ℝ) ^ 2 := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  have hcard1 : 1 ≤ Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    haveI : Nonempty (M.map (Int.castRingHom (ZMod p))).toAffine.Point := ⟨0⟩
    haveI : Finite (M.map (Int.castRingHom (ZMod p))).toAffine.Point :=
      Finite.of_injective (fun P : (M.map (Int.castRingHom (ZMod p))).toAffine.Point =>
        match P with
        | .zero => (none : Option (ZMod p × ZMod p))
        | .some (x := x) (y := y) _ => some (x, y)) (by
        intro P Q h
        cases P with
        | zero => cases Q with
          | zero => rfl
          | some hQ => simp at h
        | some hP => cases Q with
          | zero => simp at h
          | some hQ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl)
    exact Nat.card_pos
  have hcard2 := hw_card_point_le M p
  have hp2 : 2 ≤ p := hpprime.two_le
  have ht : frobeniusTraceAtPrime M p =
      (p : ℤ) + 1 - (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := rfl
  have hcard1r : (1 : ℝ) ≤ (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℝ) := by
    exact_mod_cast hcard1
  have hcard2r : (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℝ) ≤
      (p : ℝ) ^ 2 + 1 := by
    exact_mod_cast hcard2
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpple : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbound : |(frobeniusTraceAtPrime M p : ℝ)| ≤ (p : ℝ) ^ 2 := by
    rw [ht]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  calc ‖(frobeniusTraceAtPrime M p : ℂ)‖
      = |(frobeniusTraceAtPrime M p : ℝ)| := Complex.norm_intCast _
    _ ≤ (p : ℝ) ^ 2 := hbound

theorem hw_frobeniusTrace_norm_le_two (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    ‖(frobeniusTraceAtPrime M p : ℂ)‖ ≤ (p : ℝ) := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  have hcard1 : 1 ≤ Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    haveI : Nonempty (M.map (Int.castRingHom (ZMod p))).toAffine.Point := ⟨0⟩
    haveI : Finite (M.map (Int.castRingHom (ZMod p))).toAffine.Point :=
      Finite.of_injective (fun P : (M.map (Int.castRingHom (ZMod p))).toAffine.Point =>
        match P with
        | .zero => (none : Option (ZMod p × ZMod p))
        | .some (x := x) (y := y) _ => some (x, y)) (by
        intro P Q h
        cases P with
        | zero =>
          cases Q with
          | zero => rfl
          | some hQ => simp at h
        | some hP =>
          cases Q with
          | zero => simp at h
          | some hQ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl)
    exact Nat.card_pos
  have hcard2 := hw_card_point_le_two M p
  have ht : frobeniusTraceAtPrime M p =
      (p : ℤ) + 1 - (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := rfl
  have hcard1r : (1 : ℝ) ≤ (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℝ) := by
    exact_mod_cast hcard1
  have hcard2r : (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℝ) ≤
      2 * (p : ℝ) + 1 := by
    have h : (Nat.card (M.map (Int.castRingHom (ZMod p))).toAffine.Point : ℝ) ≤
        ((2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast hcard2
    push_cast at h ⊢
    linarith [h]
  have hbound : |(frobeniusTraceAtPrime M p : ℝ)| ≤ (p : ℝ) := by
    rw [ht]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  calc ‖(frobeniusTraceAtPrime M p : ℂ)‖
      = |(frobeniusTraceAtPrime M p : ℝ)| := Complex.norm_intCast _
    _ ≤ (p : ℝ) := hbound

theorem hwPrimePower_norm_le (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (k : ℕ) :
    ‖hwPrimePower M bad p k‖ ≤ (3 * (p : ℝ) ^ 2) ^ k := by
  have hpprime : p.Prime := Fact.out
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
  have ht := hw_frobeniusTrace_norm_le M p
  have hB : (0 : ℝ) ≤ 3 * (p : ℝ) ^ 2 := by positivity
  induction k using Nat.twoStepInduction with
  | zero => simp [hwPrimePower]
  | one =>
    by_cases hbad : p ∈ bad
    · simp only [hwPrimePower, dif_pos hpprime, if_pos hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖
          ≤ ‖(frobeniusTraceAtPrime M p : ℂ)‖ + 1 := by
            have h := norm_sub_le (frobeniusTraceAtPrime M p : ℂ) (1 : ℂ)
            simpa using h
        _ ≤ (p : ℝ) ^ 2 + 1 := by linarith [ht]
        _ ≤ 3 * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg ((p : ℝ) - 1)]
        _ ≤ (3 * (p : ℝ) ^ 2) ^ 1 := by simp
    · simp only [hwPrimePower, dif_pos hpprime, if_neg hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ)‖ ≤ (p : ℝ) ^ 2 := ht
        _ ≤ 3 * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg (p : ℝ)]
        _ ≤ (3 * (p : ℝ) ^ 2) ^ 1 := by simp
  | more k ih1 ih2 =>
    by_cases hbad : p ∈ bad
    · simp only [hwPrimePower, dif_pos hpprime, if_pos hbad]
      calc ‖((frobeniusTraceAtPrime M p : ℂ) - 1) * hwPrimePower M bad p (k + 1)‖
          = ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖ * ‖hwPrimePower M bad p (k + 1)‖ :=
            norm_mul _ _
        _ ≤ (3 * (p : ℝ) ^ 2) * (3 * (p : ℝ) ^ 2) ^ (k + 1) := by
            refine mul_le_mul ?_ ih2 (norm_nonneg _) hB
            calc ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖
                  ≤ ‖(frobeniusTraceAtPrime M p : ℂ)‖ + 1 := by
                    have h := norm_sub_le (frobeniusTraceAtPrime M p : ℂ) (1 : ℂ)
                    simpa using h
                _ ≤ (p : ℝ) ^ 2 + 1 := by linarith [ht]
                _ ≤ 3 * (p : ℝ) ^ 2 := by nlinarith [sq_nonneg ((p : ℝ) - 1)]
        _ = (3 * (p : ℝ) ^ 2) ^ (k + 2) :=
            (pow_succ' (3 * (p : ℝ) ^ 2) (k + 1)).symm
    · simp only [hwPrimePower, dif_pos hpprime, if_neg hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ) * hwPrimePower M bad p (k + 1) -
              (p : ℂ) * hwPrimePower M bad p k‖
          ≤ ‖(frobeniusTraceAtPrime M p : ℂ)‖ * ‖hwPrimePower M bad p (k + 1)‖ +
              (p : ℝ) * ‖hwPrimePower M bad p k‖ := by
            refine (norm_sub_le _ _).trans ?_
            simp only [norm_mul, Complex.norm_natCast]
            exact add_le_add_left le_rfl _
        _ ≤ (p : ℝ) ^ 2 * (3 * (p : ℝ) ^ 2) ^ (k + 1) +
              (p : ℝ) * (3 * (p : ℝ) ^ 2) ^ k := by
            exact add_le_add (mul_le_mul ht ih2 (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left ih1 (by positivity))
        _ ≤ (3 * (p : ℝ) ^ 2) ^ (k + 2) := by
            have hcoef : (p : ℝ) ^ 2 * (3 * (p : ℝ) ^ 2) + (p : ℝ) ≤ (3 * (p : ℝ) ^ 2) ^ 2 := by
              have h6 : (0 : ℝ) ≤ (p : ℝ) * (6 * (p : ℝ) ^ 3 - 1) :=
                mul_nonneg (by positivity) (by nlinarith [hp2r, sq_nonneg ((p : ℝ) - 1)])
              nlinarith [h6]
            calc (p : ℝ) ^ 2 * (3 * (p : ℝ) ^ 2) ^ (k + 1) + (p : ℝ) * (3 * (p : ℝ) ^ 2) ^ k
                = (3 * (p : ℝ) ^ 2) ^ k * ((p : ℝ) ^ 2 * (3 * (p : ℝ) ^ 2) + (p : ℝ)) := by
                  rw [pow_succ]; ring
              _ ≤ (3 * (p : ℝ) ^ 2) ^ k * (3 * (p : ℝ) ^ 2) ^ 2 :=
                  mul_le_mul_of_nonneg_left hcoef (by positivity)
              _ = (3 * (p : ℝ) ^ 2) ^ (k + 2) := by rw [← pow_add]


theorem hwPrimePower_norm_le_two (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (k : ℕ) :
    ‖hwPrimePower M bad p k‖ ≤ (2 * (p : ℝ)) ^ k := by
  have hpprime : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.one_le
  have ht := hw_frobeniusTrace_norm_le_two M p
  have ht1 : ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖ ≤ (p : ℝ) + 1 := by
    calc ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖
        ≤ ‖(frobeniusTraceAtPrime M p : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (p : ℝ) + 1 := by
            rw [norm_one]
            exact add_le_add ht le_rfl
  have hB : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
  induction k using Nat.twoStepInduction with
  | zero => simp [hwPrimePower]
  | one =>
    by_cases hbad : p ∈ bad
    · simp only [hwPrimePower, dif_pos hpprime, if_pos hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖ ≤ (p : ℝ) + 1 := ht1
        _ ≤ 2 * (p : ℝ) := by linarith
        _ = (2 * (p : ℝ)) ^ 1 := by simp
    · simp only [hwPrimePower, dif_pos hpprime, if_neg hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ)‖ ≤ (p : ℝ) := ht
        _ ≤ 2 * (p : ℝ) := by linarith
        _ = (2 * (p : ℝ)) ^ 1 := by simp
  | more k ih1 ih2 =>
    by_cases hbad : p ∈ bad
    · simp only [hwPrimePower, dif_pos hpprime, if_pos hbad]
      calc ‖((frobeniusTraceAtPrime M p : ℂ) - 1) * hwPrimePower M bad p (k + 1)‖
          = ‖(frobeniusTraceAtPrime M p : ℂ) - 1‖ * ‖hwPrimePower M bad p (k + 1)‖ :=
            norm_mul _ _
        _ ≤ ((p : ℝ) + 1) * (2 * (p : ℝ)) ^ (k + 1) :=
            mul_le_mul ht1 ih2 (norm_nonneg _) (by positivity)
        _ ≤ (2 * (p : ℝ)) ^ (k + 2) := by
            have hle : ((p : ℝ) + 1) * (2 * (p : ℝ)) ^ (k + 1) ≤
                (2 * (p : ℝ)) * (2 * (p : ℝ)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            refine hle.trans_eq ?_
            exact (pow_succ' _ _).symm
    · simp only [hwPrimePower, dif_pos hpprime, if_neg hbad]
      calc ‖(frobeniusTraceAtPrime M p : ℂ) * hwPrimePower M bad p (k + 1) -
              (p : ℂ) * hwPrimePower M bad p k‖
          ≤ ‖(frobeniusTraceAtPrime M p : ℂ)‖ * ‖hwPrimePower M bad p (k + 1)‖ +
              (p : ℝ) * ‖hwPrimePower M bad p k‖ := by
            refine (norm_sub_le _ _).trans ?_
            simp only [norm_mul, Complex.norm_natCast]
            exact add_le_add_left le_rfl _
        _ ≤ (p : ℝ) * (2 * (p : ℝ)) ^ (k + 1) + (p : ℝ) * (2 * (p : ℝ)) ^ k :=
            add_le_add (mul_le_mul ht ih2 (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left ih1 (by positivity))
        _ ≤ (2 * (p : ℝ)) ^ (k + 2) := by
            have hpsq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
              have h := mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) by positivity)
                (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)
              nlinarith [h]
            have hcoef : 2 * (p : ℝ) ^ 2 + (p : ℝ) ≤ (2 * (p : ℝ)) ^ 2 := by nlinarith [hpsq]
            calc (p : ℝ) * (2 * (p : ℝ)) ^ (k + 1) + (p : ℝ) * (2 * (p : ℝ)) ^ k
                = (2 * (p : ℝ)) ^ k * (2 * (p : ℝ) ^ 2 + (p : ℝ)) := by
                  rw [pow_succ]; ring
              _ ≤ (2 * (p : ℝ)) ^ k * (2 * (p : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hcoef (by positivity)
              _ = (2 * (p : ℝ)) ^ (k + 2) := by rw [← pow_add]

theorem hwCoeff_norm_le (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (n : ℕ) :
    ‖hwCoeff M bad n‖ ≤ (n : ℝ) ^ 4 + 1 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hwCoeff]
  · have hprod : ∏ p ∈ n.factorization.support, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
      have h := Nat.factorization_prod_pow_eq_self hn0
      rw [Finsupp.prod] at h
      exact_mod_cast h
    have hΩ : (2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ (n : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      rw [← hprod]
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p hp
        have hpprime : p.Prime := by
          rw [Nat.support_factorization] at hp
          exact Nat.prime_of_mem_primeFactors hp
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpprime.two_le) _
    have h3Ω : (3 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ (n : ℝ) ^ 2 := by
      calc (3 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p)
          ≤ (4 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p)) ^ 2 := by
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [h4, ← pow_mul, ← pow_mul, mul_comm (2 : ℕ)]
        _ ≤ (n : ℝ) ^ 2 := by gcongr
    rw [hwCoeff, if_neg hn0]
    calc ‖∏ p ∈ n.factorization.support, hwPrimePower M bad p (n.factorization p)‖
        = ∏ p ∈ n.factorization.support, ‖hwPrimePower M bad p (n.factorization p)‖ :=
          norm_prod _ _
      _ ≤ ∏ p ∈ n.factorization.support, (3 * (p : ℝ) ^ 2) ^ (n.factorization p) := by
          apply Finset.prod_le_prod
          · intro p _
            exact norm_nonneg _
          · intro p hp
            have hpprime : p.Prime := by
              rw [Nat.support_factorization] at hp
              exact Nat.prime_of_mem_primeFactors hp
            haveI : Fact p.Prime := ⟨hpprime⟩
            exact hwPrimePower_norm_le M bad p _
      _ = (3 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) * (n : ℝ) ^ 2 := by
          rw [← hprod]
          simp only [mul_pow, ← pow_mul, mul_comm (2 : ℕ) _, Finset.prod_mul_distrib,
            ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right h3Ω
          positivity
      _ ≤ (n : ℝ) ^ 4 + 1 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1)]

theorem hwCoeff_norm_le_two (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (n : ℕ) :
    ‖hwCoeff M bad n‖ ≤ (n : ℝ) ^ 2 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hwCoeff]
  · have hprod : ∏ p ∈ n.factorization.support, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
      have h := Nat.factorization_prod_pow_eq_self hn0
      rw [Finsupp.prod] at h
      exact_mod_cast h
    have hΩ : (2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) ≤ (n : ℝ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      rw [← hprod]
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p hp
        have hpprime : p.Prime := by
          rw [Nat.support_factorization] at hp
          exact Nat.prime_of_mem_primeFactors hp
        exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpprime.two_le) _
    rw [hwCoeff, if_neg hn0]
    calc ‖∏ p ∈ n.factorization.support, hwPrimePower M bad p (n.factorization p)‖
        = ∏ p ∈ n.factorization.support, ‖hwPrimePower M bad p (n.factorization p)‖ :=
          norm_prod _ _
      _ ≤ ∏ p ∈ n.factorization.support, (2 * (p : ℝ)) ^ (n.factorization p) := by
          apply Finset.prod_le_prod
          · intro p _
            exact norm_nonneg _
          · intro p hp
            have hpprime : p.Prime := by
              rw [Nat.support_factorization] at hp
              exact Nat.prime_of_mem_primeFactors hp
            haveI : Fact p.Prime := ⟨hpprime⟩
            exact hwPrimePower_norm_le_two M bad p _
      _ = (2 : ℝ) ^ (∑ p ∈ n.factorization.support, n.factorization p) * (n : ℝ) := by
          rw [← hprod]
          simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hΩ (by positivity)
      _ = (n : ℝ) ^ 2 := by ring

/-- Unconditional constructive `HasseWeilDirichletData W minimal` for **every**
elliptic curve `W / ℚ` and global minimal model `minimal`. -/
noncomputable def unconditionalHasseWeilDirichlet
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (minimal : GlobalMinimalModel W) :
    HasseWeilDirichletData W minimal where
  coeff := hwCoeff minimal.minimalCurve minimal.badPrimes
  coeff_zero := by simp [hwCoeff]
  coeff_one := by simp [hwCoeff]
  coeff_good_prime := by
    intro p hp hpBad
    have h1 := hwCoeff_prime_pow minimal.minimalCurve minimal.badPrimes p 1
    rw [pow_one] at h1
    rw [h1]
    dsimp [hwPrimePower]
    rw [dif_pos hp.out, if_neg hpBad]
  coeff_good_prime_power := by
    intro p hp hpBad k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hkm := hwCoeff_prime_pow minimal.minimalCurve minimal.badPrimes p (m + 2)
    have h1 := hwCoeff_prime_pow minimal.minimalCurve minimal.badPrimes p 1
    rw [pow_one] at h1
    have hprev := hwCoeff_prime_pow minimal.minimalCurve minimal.badPrimes p (m + 1)
    have hpprev := hwCoeff_prime_pow minimal.minimalCurve minimal.badPrimes p m
    rw [hkm, h1, show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl, hprev, hpprev]
    dsimp [hwPrimePower]
    rw [dif_pos hp.out, dif_pos hp.out, if_neg hpBad, if_neg hpBad]
  coeff_mul_coprime := by
    intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp [hwCoeff]
    by_cases hn : n = 0
    · subst hn; simp [hwCoeff]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    have hfact : (m * n).factorization = m.factorization + n.factorization :=
      Nat.factorization_mul hm hn
    have hdisj : Disjoint m.factorization.support n.factorization.support := by
      rw [Finset.disjoint_left]
      intro p hpm hpn
      have hpm' : p ∈ m.primeFactors := by rwa [← Nat.support_factorization]
      have hpn' : p ∈ n.primeFactors := by rwa [← Nat.support_factorization]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpm'
      have hdvd : p ∣ Nat.gcd m n :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm') (Nat.dvd_of_mem_primeFactors hpn')
      rw [hcop.gcd_eq_one] at hdvd
      exact hp_prime.not_dvd_one hdvd
    have hsupp : (m * n).factorization.support =
        m.factorization.support ∪ n.factorization.support := by
      rw [hfact, Finsupp.support_add_eq hdisj]
    rw [hwCoeff, if_neg hmn, hwCoeff, if_neg hm, hwCoeff, if_neg hn, hsupp,
      Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hpm => ?_
      have hpn0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hpm)
      rw [hfact, Finsupp.add_apply, hpn0, add_zero]
    · refine Finset.prod_congr rfl fun p hpn => ?_
      have hpm0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hpn)
      rw [hfact, Finsupp.add_apply, hpm0, zero_add]

/-- Unconditional Hasse–Weil Dirichlet data on `W11a1_globalMinimal`. -/


private theorem hwPrimePower_intCast (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ) :
    ∀ k : ℕ, ∃ m : ℤ, hwPrimePower M bad p k = (m : ℂ) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp [hwPrimePower]⟩
  | one =>
    by_cases hp : Nat.Prime p
    · haveI : Fact p.Prime := ⟨hp⟩
      by_cases hbad : p ∈ bad
      · refine ⟨frobeniusTraceAtPrime M p - 1, ?_⟩
        simp [hwPrimePower, dif_pos hp, if_pos hbad]
      · refine ⟨frobeniusTraceAtPrime M p, ?_⟩
        simp [hwPrimePower, dif_pos hp, if_neg hbad]
    · exact ⟨0, by simp [hwPrimePower, dif_neg hp]⟩
  | more k ih1 ih2 =>
    obtain ⟨m1, hm1⟩ := ih1
    obtain ⟨m2, hm2⟩ := ih2
    by_cases hp : Nat.Prime p
    · haveI : Fact p.Prime := ⟨hp⟩
      by_cases hbad : p ∈ bad
      · refine ⟨(frobeniusTraceAtPrime M p - 1) * m2, ?_⟩
        simp only [hwPrimePower, dif_pos hp, if_pos hbad, hm2]
        push_cast
        ring
      · refine ⟨frobeniusTraceAtPrime M p * m2 - (p : ℤ) * m1, ?_⟩
        simp only [hwPrimePower, dif_pos hp, if_neg hbad, hm1, hm2]
        push_cast
        ring
    · exact ⟨0, by simp [hwPrimePower, dif_neg hp]⟩

theorem unconditionalHasseWeilDirichlet_coeff_prime_pow_eq
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (unconditionalHasseWeilDirichlet W m).coeff (p ^ k) =
      hwPrimePower m.minimalCurve m.badPrimes p k :=
  hwCoeff_prime_pow m.minimalCurve m.badPrimes p k

theorem unconditionalHasseWeilDirichlet_coeff_intCast
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (n : ℕ) :
    ∃ k : ℤ, (unconditionalHasseWeilDirichlet W m).coeff n = (k : ℂ) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, by simp [unconditionalHasseWeilDirichlet, hwCoeff]⟩
  · have hex : ∀ p : ℕ, ∃ k : ℤ, hwPrimePower m.minimalCurve m.badPrimes p
        (n.factorization p) = (k : ℂ) :=
      fun p => hwPrimePower_intCast _ _ p _
    choose f hf using hex
    refine ⟨∏ p ∈ n.factorization.support, f p, ?_⟩
    show hwCoeff m.minimalCurve m.badPrimes n = _
    rw [hwCoeff, if_neg hn0, Int.cast_prod]
    exact Finset.prod_congr rfl fun p _ => hf p

theorem unconditionalHasseWeilDirichlet_coeff_im_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (n : ℕ) :
    ((unconditionalHasseWeilDirichlet W m).coeff n).im = 0 := by
  obtain ⟨k, hk⟩ := unconditionalHasseWeilDirichlet_coeff_intCast W m n
  rw [hk]
  simp

theorem hwPrimePower_add_two (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (k : ℕ) :
    hwPrimePower M bad p (k + 2) =
      if p ∈ bad then
        ((frobeniusTraceAtPrime M p : ℂ) - 1) * hwPrimePower M bad p (k + 1)
      else
        (frobeniusTraceAtPrime M p : ℂ) * hwPrimePower M bad p (k + 1) -
          (p : ℂ) * hwPrimePower M bad p k := by
  have hpprime : p.Prime := Fact.out
  simp [hwPrimePower, dif_pos hpprime]

theorem sum_pow_mul_pow_recurrence (α β : ℂ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 3), α ^ (k + 2 - i) * β ^ i) =
      (α + β) * (∑ i ∈ Finset.range (k + 2), α ^ (k + 1 - i) * β ^ i) -
        α * β * (∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i) := by
  have hB : (∑ i ∈ Finset.range (k + 3), α ^ (k + 2 - i) * β ^ i) =
      (∑ i ∈ Finset.range (k + 2), α ^ (k + 2 - i) * β ^ i) + β ^ (k + 2) := by
    rw [Finset.sum_range_succ]
    simp
  have hα : α * (∑ i ∈ Finset.range (k + 2), α ^ (k + 1 - i) * β ^ i) =
      (∑ i ∈ Finset.range (k + 3), α ^ (k + 2 - i) * β ^ i) - β ^ (k + 2) := by
    rw [Finset.mul_sum, hB, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hik : k + 2 - i = (k + 1 - i) + 1 := by omega
    rw [hik, pow_succ]
    ring
  have hβ : β * (∑ i ∈ Finset.range (k + 2), α ^ (k + 1 - i) * β ^ i) =
      (∑ i ∈ Finset.range (k + 3), α ^ (k + 2 - i) * β ^ i) - α ^ (k + 2) := by
    have hB2 : (∑ i ∈ Finset.range (k + 3), α ^ (k + 2 - i) * β ^ i) =
        α ^ (k + 2) + ∑ i ∈ Finset.range (k + 2), α ^ (k + 1 - i) * β ^ (i + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hik : k + 2 - (i + 1) = k + 1 - i := by omega
        rw [hik]
    rw [Finset.mul_sum, hB2, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  have hαβ : α * β * (∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i) =
      β * (∑ i ∈ Finset.range (k + 2), α ^ (k + 1 - i) * β ^ i) - β ^ (k + 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_range_succ (fun i => β * (α ^ (k + 1 - i) * β ^ i)) (k + 1)]
    simp only [Nat.sub_self, pow_zero, mul_one, one_mul, ← pow_succ']
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hik : k + 1 - i = (k - i) + 1 := by omega
    rw [hik, pow_succ]
    ring
  rw [add_mul, hαβ, hα, hβ]
  ring

theorem hwPrimePower_eq_sum_good (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad) (α β : ℂ)
    (hαβ : α + β = (frobeniusTraceAtPrime M p : ℂ)) (hαβ' : α * β = (p : ℂ)) (k : ℕ) :
    hwPrimePower M bad p k = ∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i := by
  have hpprime : p.Prime := Fact.out
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [hwPrimePower, Finset.sum_range_succ]
  | one =>
    simp only [hwPrimePower, dif_pos hpprime, if_neg hbad]
    simp [Finset.sum_range_succ, hαβ]
  | more k ih1 ih2 =>
    rw [hwPrimePower_add_two, if_neg hbad, ih2, ih1, ← hαβ, ← hαβ']
    exact (sum_pow_mul_pow_recurrence α β k).symm

theorem hwPrimePower_norm_le_of_roots (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad) (α β : ℂ)
    (hαβ : α + β = (frobeniusTraceAtPrime M p : ℂ)) (hαβ' : α * β = (p : ℂ))
    (B : ℝ) (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (k : ℕ) :
    ‖hwPrimePower M bad p k‖ ≤ ((k + 1 : ℕ) : ℝ) * B ^ k := by
  rw [hwPrimePower_eq_sum_good M bad p hbad α β hαβ hαβ' k]
  calc ‖∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i‖
      ≤ ∑ i ∈ Finset.range (k + 1), ‖α ^ (k - i) * β ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (k + 1), ‖α‖ ^ (k - i) * ‖β‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_pow, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (k + 1), B ^ k := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hik : k - i + i = k := by omega
        calc ‖α‖ ^ (k - i) * ‖β‖ ^ i ≤ B ^ (k - i) * B ^ i :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg α) hα _)
                (pow_le_pow_left₀ (norm_nonneg β) hβ _) (by positivity)
                (pow_nonneg (le_trans (norm_nonneg α) hα) _)
          _ = B ^ k := by rw [← pow_add, hik]
    _ = ((k + 1 : ℕ) : ℝ) * B ^ k := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_frobenius_roots (M : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ α β : ℂ, α + β = (frobeniusTraceAtPrime M p : ℂ) ∧ α * β = (p : ℂ) ∧
      ‖α‖ ≤ (p : ℝ) ∧ ‖β‖ ≤ (p : ℝ) ∧
      ((frobeniusTraceAtPrime M p : ℝ) ^ 2 ≤ 4 * (p : ℝ) →
        ‖α‖ ≤ Real.sqrt (p : ℝ) ∧ ‖β‖ ≤ Real.sqrt (p : ℝ)) := by
  classical
  have hpprime : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpprime.ne_zero⟩
  set t : ℤ := frobeniusTraceAtPrime M p with ht_def
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.one_le
  have htabs : |(t : ℝ)| ≤ (p : ℝ) := by
    have h := hw_frobeniusTrace_norm_le_two M p
    rwa [Complex.norm_intCast] at h
  by_cases hdisc : (0 : ℝ) ≤ (t : ℝ) ^ 2 - 4 * (p : ℝ)
  · set s : ℝ := Real.sqrt ((t : ℝ) ^ 2 - 4 * (p : ℝ)) with hs_def
    have hs2 : s ^ 2 = (t : ℝ) ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt hdisc
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    refine ⟨(((t : ℝ) + s) / 2 : ℝ), (((t : ℝ) - s) / 2 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · push_cast
      ring
    · have hreal : (((t : ℝ) + s) / 2) * (((t : ℝ) - s) / 2) = (p : ℝ) := by
        linear_combination -hs2 / 4
      simp only [← Complex.ofReal_mul, hreal]
      exact Complex.ofReal_natCast p
    · have hsle : s ≤ |(t : ℝ)| := by
        have h1 : ((t : ℝ) ^ 2 - 4 * (p : ℝ)) ≤ (t : ℝ) ^ 2 := by
          nlinarith [hppos.le]
        calc s = Real.sqrt ((t : ℝ) ^ 2 - 4 * (p : ℝ)) := rfl
          _ ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
          _ = |(t : ℝ)| := Real.sqrt_sq_eq_abs _
      rw [Complex.norm_real]
      calc |((t : ℝ) + s) / 2| = |(t : ℝ) + s| / 2 := by
            rw [abs_div]
            norm_num
        _ ≤ (|(t : ℝ)| + s) / 2 := by
            gcongr
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_of_nonneg hs_nonneg]
        _ ≤ |(t : ℝ)| := by linarith [hsle, abs_nonneg (t : ℝ)]
        _ ≤ (p : ℝ) := htabs
    · have hsle : s ≤ |(t : ℝ)| := by
        have h1 : ((t : ℝ) ^ 2 - 4 * (p : ℝ)) ≤ (t : ℝ) ^ 2 := by
          nlinarith [hppos.le]
        calc s = Real.sqrt ((t : ℝ) ^ 2 - 4 * (p : ℝ)) := rfl
          _ ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
          _ = |(t : ℝ)| := Real.sqrt_sq_eq_abs _
      rw [Complex.norm_real]
      calc |((t : ℝ) - s) / 2| = |(t : ℝ) - s| / 2 := by
            rw [abs_div]
            norm_num
        _ ≤ (|(t : ℝ)| + s) / 2 := by
            gcongr
            calc |(t : ℝ) - s| ≤ |(t : ℝ)| + |s| := abs_sub _ _
              _ = |(t : ℝ)| + s := by rw [abs_of_nonneg hs_nonneg]
        _ ≤ |(t : ℝ)| := by linarith [hsle, abs_nonneg (t : ℝ)]
        _ ≤ (p : ℝ) := htabs
    · intro ht2
      have hdisc0 : (t : ℝ) ^ 2 - 4 * (p : ℝ) = 0 := by linarith [hdisc, ht2]
      have hs0 : s = 0 := by
        rw [hs_def, hdisc0, Real.sqrt_zero]
      have htbound : |(t : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
        have h1 : |(t : ℝ)| = Real.sqrt ((t : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        have h2 : Real.sqrt ((t : ℝ) ^ 2) ≤ Real.sqrt (4 * (p : ℝ)) :=
          Real.sqrt_le_sqrt ht2
        have h3 : Real.sqrt (4 * (p : ℝ)) = 2 * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num [show Real.sqrt (4 : ℝ) = 2 from by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        linarith [h1, h2, h3.le]
      constructor
      · rw [hs0, Complex.norm_real, Real.norm_eq_abs]
        simp only [add_zero, abs_div, abs_two]
        linarith [htbound]
      · rw [hs0, Complex.norm_real, Real.norm_eq_abs]
        simp only [sub_zero, abs_div, abs_two]
        linarith [htbound]
  · push_neg at hdisc
    set s : ℝ := Real.sqrt (4 * (p : ℝ) - (t : ℝ) ^ 2) with hs_def
    have hs2 : s ^ 2 = 4 * (p : ℝ) - (t : ℝ) ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hreal : (t : ℝ) ^ 2 + s ^ 2 = 4 * (p : ℝ) := by linarith [hs2]
    refine ⟨(((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) / 2,
      (((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast
      ring
    · have hI : ((s : ℂ) * Complex.I) ^ 2 = -((s ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_neg, mul_one]
      have hprod : (((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
          (((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) =
            (((t : ℝ) : ℂ)) ^ 2 + ((s : ℂ)) ^ 2 := by
        have hexp : (((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
            (((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) =
            (((t : ℝ) : ℂ)) ^ 2 - (((s : ℂ) * Complex.I)) ^ 2 := by ring
        rw [hexp, hI]
        push_cast
        ring
      rw [div_mul_div_comm, hprod]
      have hcast : (((t : ℝ) : ℂ)) ^ 2 + ((s : ℂ)) ^ 2 = ((4 * (p : ℝ) : ℝ) : ℂ) := by
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, hreal]
      rw [hcast]
      push_cast
      ring
    · have hnormsq : ‖(((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) / 2‖ ^ 2 = (p : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add_mul_I, hreal,
          show Complex.normSq (2 : ℂ) = 4 by rw [Complex.normSq_apply]; norm_num]
        ring
      have hnorm : ‖(((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) / 2‖ = Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnormsq]
      rw [hnorm]
      calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [mul_nonneg hppos.le (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]
        _ = (p : ℝ) := Real.sqrt_sq hppos.le
    · have hnormsq : ‖(((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2‖ ^ 2 = (p : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq]
        have hform : (((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2 =
            (((t : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) / 2 := by
          push_cast
          ring
        rw [hform, Complex.normSq_div, Complex.normSq_add_mul_I,
          show (-s) ^ 2 = s ^ 2 by ring, hreal,
          show Complex.normSq (2 : ℂ) = 4 by rw [Complex.normSq_apply]; norm_num]
        ring
      have hnorm : ‖(((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2‖ = Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnormsq]
      rw [hnorm]
      calc Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [mul_nonneg hppos.le (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]
        _ = (p : ℝ) := Real.sqrt_sq hppos.le
    · intro _
      have hnormsqα : ‖(((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) / 2‖ ^ 2 = (p : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add_mul_I, hreal,
          show Complex.normSq (2 : ℂ) = 4 by rw [Complex.normSq_apply]; norm_num]
        ring
      have hnormsqβ : ‖(((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2‖ ^ 2 = (p : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq]
        have hform : (((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2 =
            (((t : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) / 2 := by
          push_cast
          ring
        rw [hform, Complex.normSq_div, Complex.normSq_add_mul_I,
          show (-s) ^ 2 = s ^ 2 by ring, hreal,
          show Complex.normSq (2 : ℂ) = 4 by rw [Complex.normSq_apply]; norm_num]
        ring
      constructor
      · have hnorm : ‖(((t : ℝ) : ℂ) + (s : ℂ) * Complex.I) / 2‖ = Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hnormsqα]
        rw [hnorm]
      · have hnorm : ‖(((t : ℝ) : ℂ) - (s : ℂ) * Complex.I) / 2‖ = Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hnormsqβ]
        rw [hnorm]

theorem hwPrimePower_norm_le_good (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad) (k : ℕ) :
    ‖hwPrimePower M bad p k‖ ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  obtain ⟨α, β, hαβ, hαβ', hα, hβ, _⟩ := exists_frobenius_roots M p
  exact hwPrimePower_norm_le_of_roots M bad p hbad α β hαβ hαβ' (p : ℝ) hα hβ k

theorem hwPrimePower_norm_le_good_of_hasse (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad)
    (ht2 : (frobeniusTraceAtPrime M p : ℝ) ^ 2 ≤ 4 * (p : ℝ)) (k : ℕ) :
    ‖hwPrimePower M bad p k‖ ≤ ((k + 1 : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ k := by
  obtain ⟨α, β, hαβ, hαβ', _, _, hsqrt⟩ := exists_frobenius_roots M p
  obtain ⟨hα, hβ⟩ := hsqrt ht2
  exact hwPrimePower_norm_le_of_roots M bad p hbad α β hαβ hαβ' _ hα hβ k

theorem hwLocalFactor_good (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad) (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    ∑' e, hwPrimePower M bad p e * ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      (1 - (frobeniusTraceAtPrime M p : ℂ) * (p : ℂ) ^ (-(x : ℂ)) +
        (p : ℂ) * ((p : ℂ) ^ (-(x : ℂ))) ^ 2)⁻¹ := by
  classical
  have hpprime : p.Prime := Fact.out
  set z : ℂ := (p : ℂ) ^ (-(x : ℂ)) with hz_def
  set t : ℂ := (frobeniusTraceAtPrime M p : ℂ) with ht_def
  set u : ℕ → ℂ := fun e => hwPrimePower M bad p e * z ^ e with hu_def
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-x) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; ring
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hz_def, e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr hpprime.pos) _)]
  have hratio : 2 * (p : ℝ) * (p : ℝ) ^ (-x) < 1 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have h1 : 2 * (p : ℝ) < (p : ℝ) ^ ((5 : ℝ) / 2) := by
      have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
        have h1p : (1 : ℝ) < (p : ℝ) := by linarith
        simpa using h1p
      have h2p : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hppos.le (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
      have heq : (p : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
        rw [show ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hppos,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [heq]
      calc 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := h2p
        _ < (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
            have h := mul_lt_mul_of_pos_left hsqrt (pow_pos hppos 2)
            simpa using h
    have h2 : (p : ℝ) ^ ((5 : ℝ) / 2) ≤ (p : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpprime.one_le) (le_of_lt hx)
    have h3 : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
    have h4 : (p : ℝ) ^ (-x) = ((p : ℝ) ^ x)⁻¹ := by rw [Real.rpow_neg (by positivity)]
    rw [h4]
    exact (div_lt_one h3).mpr (lt_of_lt_of_le h1 h2)
  have hsum : Summable u := by
    refine Summable.of_norm_bounded (g := fun e => (2 * (p : ℝ) * (p : ℝ) ^ (-x)) ^ e)
      (summable_geometric_of_lt_one (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _)) hratio) (fun e => ?_)
    rw [hu_def]
    simp only [norm_mul, norm_pow, hz_norm]
    have hb := hwPrimePower_norm_le_two M bad p e
    calc ‖hwPrimePower M bad p e‖ * ((p : ℝ) ^ (-x)) ^ e
        ≤ (2 * (p : ℝ)) ^ e * ((p : ℝ) ^ (-x)) ^ e :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (2 * (p : ℝ) * (p : ℝ) ^ (-x)) ^ e := (mul_pow _ _ _).symm
  have hS : HasSum u (∑' e, u e) := hsum.hasSum
  -- shifted sequences
  set f1 : ℕ → ℂ := fun e => if e = 0 then 0 else (t * z) * u (e - 1) with hf1_def
  set f2 : ℕ → ℂ := fun e => if e < 2 then 0 else (p : ℂ) * z ^ 2 * u (e - 2) with hf2_def
  have hf1 : HasSum f1 ((t * z) * ∑' e, u e) := by
    have h2 := (hasSum_nat_add_iff' (f := f1) (g := (t * z) * ∑' e, u e) 1).mp ?_
    · exact h2
    · have heq : (fun n => f1 (n + 1)) = (fun n => (t * z) * u n) := by
        funext n
        simp [hf1_def]
      rw [heq]
      simpa [hf1_def] using hS.mul_left (t * z)
  have hf2 : HasSum f2 (((p : ℂ) * z ^ 2) * ∑' e, u e) := by
    have h2 := (hasSum_nat_add_iff' (f := f2) (g := ((p : ℂ) * z ^ 2) * ∑' e, u e) 2).mp ?_
    · exact h2
    · have heq : (fun n => f2 (n + 2)) = (fun n => ((p : ℂ) * z ^ 2) * u n) := by
        funext n
        simp [hf2_def]
      rw [heq]
      simpa [hf2_def, Finset.sum_range_succ] using hS.mul_left ((p : ℂ) * z ^ 2)
  set v : ℕ → ℂ := fun e => u e - f1 e + f2 e with hv_def
  have hv : HasSum v ((∑' e, u e) - (t * z) * ∑' e, u e + ((p : ℂ) * z ^ 2) * ∑' e, u e) :=
    (hS.sub hf1).add hf2
  have hv0 : ∀ e ≠ 0, v e = 0 := by
    intro e he
    rcases e with _ | _ | e
    · exact absurd rfl he
    · -- e = 1
      have ha1 : hwPrimePower M bad p 1 = t := by
        simp [hwPrimePower, dif_pos hpprime, if_neg hbad, ht_def]
      simp [hv_def, hf1_def, hf2_def, hu_def, ha1, ht_def, hwPrimePower, dif_pos hpprime, if_neg hbad]
    · have hrec := hwPrimePower_add_two M bad p e
      rw [if_neg hbad] at hrec
      simp only [hv_def, hf1_def, hf2_def, hu_def]
      rw [show e = e + 2 - 2 from rfl]
      simp only [Nat.add_sub_cancel]
      rw [hrec]
      simp [ht_def, hwPrimePower]
      rw [if_neg (by omega : ¬ (e + 1 + 1 < 2))]
      ring
  have hv1 : HasSum v 1 := by
    have h0 : v 0 = 1 := by simp [hv_def, hf1_def, hf2_def, hu_def, hwPrimePower]
    rw [← h0]
    exact hasSum_single 0 hv0
  have hmul : (1 - t * z + (p : ℂ) * z ^ 2) * (∑' e, u e) = 1 := by
    have huniq := hv.unique hv1
    calc (1 - t * z + (p : ℂ) * z ^ 2) * (∑' e, u e)
        = (∑' e, u e) - (t * z) * (∑' e, u e) + ((p : ℂ) * z ^ 2) * (∑' e, u e) := by ring
      _ = 1 := huniq
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)

theorem hwLocalFactor_good_of_hasse (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∉ bad)
    (ht2 : (frobeniusTraceAtPrime M p : ℝ) ^ 2 ≤ 4 * (p : ℝ))
    (x : ℝ) (hx : (3 : ℝ) / 2 < x) :
    ∑' e, hwPrimePower M bad p e * ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      (1 - (frobeniusTraceAtPrime M p : ℂ) * (p : ℂ) ^ (-(x : ℂ)) +
        (p : ℂ) * ((p : ℂ) ^ (-(x : ℂ))) ^ 2)⁻¹ := by
  classical
  have hpprime : p.Prime := Fact.out
  set z : ℂ := (p : ℂ) ^ (-(x : ℂ)) with hz_def
  set t : ℂ := (frobeniusTraceAtPrime M p : ℂ) with ht_def
  set u : ℕ → ℂ := fun e => hwPrimePower M bad p e * z ^ e with hu_def
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-x) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; ring
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hz_def, e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr hpprime.pos) _)]
  have hratio : 2 * Real.sqrt (p : ℝ) * (p : ℝ) ^ (-x) < 1 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have h1 : 2 * Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 2) := by
      have heq : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [show ((3 : ℝ) / 2) = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hppos,
          Real.rpow_natCast, pow_one, Real.sqrt_eq_rpow]
      rw [heq]
      have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hppos
      exact mul_le_mul_of_nonneg_right hp2 hsqrtpos.le
    have h2 : (p : ℝ) ^ ((3 : ℝ) / 2) < (p : ℝ) ^ x :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hpprime.one_lt) hx
    have h3 : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
    have h4 : (p : ℝ) ^ (-x) = ((p : ℝ) ^ x)⁻¹ := by rw [Real.rpow_neg (by positivity)]
    rw [h4]
    exact (div_lt_one h3).mpr (lt_of_le_of_lt h1 h2)
  have hk1le : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ((k + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := by linarith [ih, h2]
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hsum : Summable u := by
    refine Summable.of_norm_bounded (g := fun e => (2 * Real.sqrt (p : ℝ) * (p : ℝ) ^ (-x)) ^ e)
      (summable_geometric_of_lt_one (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _)) hratio) (fun e => ?_)
    rw [hu_def]
    simp only [norm_mul, norm_pow, hz_norm]
    have hb := hwPrimePower_norm_le_good_of_hasse M bad p hbad ht2 e
    have hb2 : ‖hwPrimePower M bad p e‖ ≤ (2 * Real.sqrt (p : ℝ)) ^ e := by
      calc ‖hwPrimePower M bad p e‖
          ≤ ((e + 1 : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ e := hb
        _ ≤ (2 : ℝ) ^ e * (Real.sqrt (p : ℝ)) ^ e := by
            apply mul_le_mul_of_nonneg_right (hk1le e) (by positivity)
        _ = (2 * Real.sqrt (p : ℝ)) ^ e := (mul_pow _ _ _).symm
    calc ‖hwPrimePower M bad p e‖ * ((p : ℝ) ^ (-x)) ^ e
        ≤ (2 * Real.sqrt (p : ℝ)) ^ e * ((p : ℝ) ^ (-x)) ^ e :=
          mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = (2 * Real.sqrt (p : ℝ) * (p : ℝ) ^ (-x)) ^ e := (mul_pow _ _ _).symm
  have hS : HasSum u (∑' e, u e) := hsum.hasSum
  -- shifted sequences
  set f1 : ℕ → ℂ := fun e => if e = 0 then 0 else (t * z) * u (e - 1) with hf1_def
  set f2 : ℕ → ℂ := fun e => if e < 2 then 0 else (p : ℂ) * z ^ 2 * u (e - 2) with hf2_def
  have hf1 : HasSum f1 ((t * z) * ∑' e, u e) := by
    have h2 := (hasSum_nat_add_iff' (f := f1) (g := (t * z) * ∑' e, u e) 1).mp ?_
    · exact h2
    · have heq : (fun n => f1 (n + 1)) = (fun n => (t * z) * u n) := by
        funext n
        simp [hf1_def]
      rw [heq]
      simpa [hf1_def] using hS.mul_left (t * z)
  have hf2 : HasSum f2 (((p : ℂ) * z ^ 2) * ∑' e, u e) := by
    have h2 := (hasSum_nat_add_iff' (f := f2) (g := ((p : ℂ) * z ^ 2) * ∑' e, u e) 2).mp ?_
    · exact h2
    · have heq : (fun n => f2 (n + 2)) = (fun n => ((p : ℂ) * z ^ 2) * u n) := by
        funext n
        simp [hf2_def]
      rw [heq]
      simpa [hf2_def, Finset.sum_range_succ] using hS.mul_left ((p : ℂ) * z ^ 2)
  set v : ℕ → ℂ := fun e => u e - f1 e + f2 e with hv_def
  have hv : HasSum v ((∑' e, u e) - (t * z) * ∑' e, u e + ((p : ℂ) * z ^ 2) * ∑' e, u e) :=
    (hS.sub hf1).add hf2
  have hv0 : ∀ e ≠ 0, v e = 0 := by
    intro e he
    rcases e with _ | _ | e
    · exact absurd rfl he
    · -- e = 1
      have ha1 : hwPrimePower M bad p 1 = t := by
        simp [hwPrimePower, dif_pos hpprime, if_neg hbad, ht_def]
      simp [hv_def, hf1_def, hf2_def, hu_def, ha1, ht_def, hwPrimePower, dif_pos hpprime, if_neg hbad]
    · have hrec := hwPrimePower_add_two M bad p e
      rw [if_neg hbad] at hrec
      simp only [hv_def, hf1_def, hf2_def, hu_def]
      rw [show e = e + 2 - 2 from rfl]
      simp only [Nat.add_sub_cancel]
      rw [hrec]
      simp [ht_def, hwPrimePower]
      rw [if_neg (by omega : ¬ (e + 1 + 1 < 2))]
      ring
  have hv1 : HasSum v 1 := by
    have h0 : v 0 = 1 := by simp [hv_def, hf1_def, hf2_def, hu_def, hwPrimePower]
    rw [← h0]
    exact hasSum_single 0 hv0
  have hmul : (1 - t * z + (p : ℂ) * z ^ 2) * (∑' e, u e) = 1 := by
    have huniq := hv.unique hv1
    calc (1 - t * z + (p : ℂ) * z ^ 2) * (∑' e, u e)
        = (∑' e, u e) - (t * z) * (∑' e, u e) + ((p : ℂ) * z ^ 2) * (∑' e, u e) := by ring
      _ = 1 := huniq
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)

theorem hwLocalFactor_bad (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∈ bad) (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    ∑' e, hwPrimePower M bad p e * ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      (1 - ((frobeniusTraceAtPrime M p : ℂ) - 1) * (p : ℂ) ^ (-(x : ℂ)))⁻¹ := by
  classical
  have hpprime : p.Prime := Fact.out
  set z : ℂ := (p : ℂ) ^ (-(x : ℂ)) with hz_def
  set t : ℂ := (frobeniusTraceAtPrime M p : ℂ) with ht_def
  set u : ℕ → ℂ := fun e => hwPrimePower M bad p e * z ^ e with hu_def
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-x) := by
    have e1 : ((p : ℂ)) = ((p : ℝ) : ℂ) := by push_cast; ring
    have e2 : (-((x : ℝ) : ℂ)) = ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [hz_def, e1, e2, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr hpprime.pos) _)]
  have hratio : 2 * (p : ℝ) * (p : ℝ) ^ (-x) < 1 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have h1 : 2 * (p : ℝ) < (p : ℝ) ^ ((5 : ℝ) / 2) := by
      have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
        have h1p : (1 : ℝ) < (p : ℝ) := by linarith
        simpa using h1p
      have h2p : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hppos.le (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)]
      have heq : (p : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
        rw [show ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hppos,
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [heq]
      calc 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := h2p
        _ < (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) := by
            have h := mul_lt_mul_of_pos_left hsqrt (pow_pos hppos 2)
            simpa using h
    have h2 : (p : ℝ) ^ ((5 : ℝ) / 2) ≤ (p : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpprime.one_le) (le_of_lt hx)
    have h3 : (0 : ℝ) < (p : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast hpprime.pos) _
    have h4 : (p : ℝ) ^ (-x) = ((p : ℝ) ^ x)⁻¹ := by rw [Real.rpow_neg (by positivity)]
    rw [h4]
    exact (div_lt_one h3).mpr (lt_of_lt_of_le h1 h2)
  have hsum : Summable u := by
    refine Summable.of_norm_bounded (g := fun e => (2 * (p : ℝ) * (p : ℝ) ^ (-x)) ^ e)
      (summable_geometric_of_lt_one (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _)) hratio) (fun e => ?_)
    rw [hu_def]
    simp only [norm_mul, norm_pow, hz_norm]
    have hb := hwPrimePower_norm_le_two M bad p e
    calc ‖hwPrimePower M bad p e‖ * ((p : ℝ) ^ (-x)) ^ e
        ≤ (2 * (p : ℝ)) ^ e * ((p : ℝ) ^ (-x)) ^ e :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (2 * (p : ℝ) * (p : ℝ) ^ (-x)) ^ e := (mul_pow _ _ _).symm
  have hS : HasSum u (∑' e, u e) := hsum.hasSum
  have hrec : ∀ e : ℕ, hwPrimePower M bad p (e + 1) =
      ((frobeniusTraceAtPrime M p : ℂ) - 1) * hwPrimePower M bad p e := by
    intro e
    cases e with
    | zero =>
      simp [hwPrimePower, dif_pos hpprime, if_pos hbad]
    | succ e =>
      have h := hwPrimePower_add_two M bad p e
      rw [if_pos hbad] at h
      exact h
  set f1 : ℕ → ℂ := fun e => if e = 0 then 0 else ((t - 1) * z) * u (e - 1) with hf1_def
  have hf1 : HasSum f1 (((t - 1) * z) * ∑' e, u e) := by
    have h2 := (hasSum_nat_add_iff' (f := f1) (g := ((t - 1) * z) * ∑' e, u e) 1).mp ?_
    · exact h2
    · have heq : (fun n => f1 (n + 1)) = (fun n => ((t - 1) * z) * u n) := by
        funext n
        simp [hf1_def]
      rw [heq]
      simpa [hf1_def] using hS.mul_left ((t - 1) * z)
  set v : ℕ → ℂ := fun e => u e - f1 e with hv_def
  have hv : HasSum v ((∑' e, u e) - ((t - 1) * z) * ∑' e, u e) := hS.sub hf1
  have hv0 : ∀ e ≠ 0, v e = 0 := by
    intro e he
    have hstep : u (e) = ((t - 1) * z) * u (e - 1) := by
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      simp only [hu_def, Nat.add_sub_cancel]
      rw [hrec e']
      simp [ht_def, pow_succ]
      ring
    simp [hv_def, hf1_def, he, hstep]
  have hv1 : HasSum v 1 := by
    have h0 : v 0 = 1 := by simp [hv_def, hf1_def, hu_def, hwPrimePower]
    rw [← h0]
    exact hasSum_single 0 hv0
  have hmul : (1 - (t - 1) * z) * (∑' e, u e) = 1 := by
    have huniq := hv.unique hv1
    calc (1 - (t - 1) * z) * (∑' e, u e)
        = (∑' e, u e) - ((t - 1) * z) * (∑' e, u e) := by ring
      _ = 1 := huniq
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)


theorem unconditionalHasseWeilDirichlet_local_factor
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (x : ℝ) (hx : (5 : ℝ) / 2 < x) :
    ∑' e, (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) *
        ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      if p ∈ m.badPrimes then
        (1 - ((frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1) *
          (p : ℂ) ^ (-(x : ℂ)))⁻¹
      else
        (1 - (frobeniusTraceAtPrime m.minimalCurve p : ℂ) * (p : ℂ) ^ (-(x : ℂ)) +
          (p : ℂ) * ((p : ℂ) ^ (-(x : ℂ))) ^ 2)⁻¹ := by
  classical
  have hterm : ∀ e : ℕ, (unconditionalHasseWeilDirichlet W m).coeff (p ^ e) *
        ((p : ℂ) ^ (-(x : ℂ))) ^ e =
      hwPrimePower m.minimalCurve m.badPrimes p e * ((p : ℂ) ^ (-(x : ℂ))) ^ e := by
    intro e
    show hwCoeff m.minimalCurve m.badPrimes (p ^ e) * _ = _
    rw [hwCoeff_prime_pow]
  rw [tsum_congr hterm]
  by_cases hbad : p ∈ m.badPrimes
  · simp only [if_pos hbad]
    exact hwLocalFactor_bad _ _ _ hbad x hx
  · simp only [if_neg hbad]
    exact hwLocalFactor_good _ _ _ hbad x hx

theorem unconditionalHasseWeilDirichlet_coeff_norm_le
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (n : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff n‖ ≤ (n : ℝ) ^ 4 + 1 :=
  hwCoeff_norm_le (m.minimalCurve) (m.badPrimes) n

theorem unconditionalHasseWeilDirichlet_coeff_norm_le_two
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (n : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff n‖ ≤ (n : ℝ) ^ 2 :=
  hwCoeff_norm_le_two (m.minimalCurve) (m.badPrimes) n

theorem unconditionalHasseWeilDirichlet_coeff_prime_pow_norm_le_good
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (hbad : p ∉ m.badPrimes) (k : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff (p ^ k)‖ ≤ ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ k := by
  show ‖hwCoeff m.minimalCurve m.badPrimes (p ^ k)‖ ≤ _
  rw [hwCoeff_prime_pow]
  exact hwPrimePower_norm_le_good _ _ _ hbad k

theorem unconditionalHasseWeilDirichlet_coeff_prime_pow_norm_le_good_of_hasse
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (hbad : p ∉ m.badPrimes)
    (ht2 : (frobeniusTraceAtPrime m.minimalCurve p : ℝ) ^ 2 ≤ 4 * (p : ℝ)) (k : ℕ) :
    ‖(unconditionalHasseWeilDirichlet W m).coeff (p ^ k)‖ ≤
      ((k + 1 : ℕ) : ℝ) * (Real.sqrt (p : ℝ)) ^ k := by
  show ‖hwCoeff m.minimalCurve m.badPrimes (p ^ k)‖ ≤ _
  rw [hwCoeff_prime_pow]
  exact hwPrimePower_norm_le_good_of_hasse _ _ _ hbad ht2 k

theorem hwPrimePower_bad_pow (M : WeierstrassCurve ℤ) (bad : Finset ℕ) (p : ℕ)
    [Fact p.Prime] (hbad : p ∈ bad) (k : ℕ) :
    hwPrimePower M bad p k = ((frobeniusTraceAtPrime M p : ℂ) - 1) ^ k := by
  have hpprime : p.Prime := Fact.out
  induction k using Nat.twoStepInduction with
  | zero => simp [hwPrimePower]
  | one => simp [hwPrimePower, dif_pos hpprime, if_pos hbad]
  | more k ih1 ih2 =>
    rw [hwPrimePower_add_two, if_pos hbad, ih2]
    exact (pow_succ' _ _).symm

theorem unconditionalHasseWeilDirichlet_coeff_bad_prime_pow
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W)
    (p : ℕ) [Fact p.Prime] (hbad : p ∈ m.badPrimes) (k : ℕ) :
    (unconditionalHasseWeilDirichlet W m).coeff (p ^ k) =
      ((frobeniusTraceAtPrime m.minimalCurve p : ℂ) - 1) ^ k := by
  show hwCoeff m.minimalCurve m.badPrimes (p ^ k) = _
  rw [hwCoeff_prime_pow]
  exact hwPrimePower_bad_pow _ _ _ hbad k

noncomputable def W11a1_dirichlet :
    HasseWeilDirichletData W11a1 W11a1_globalMinimal :=
  unconditionalHasseWeilDirichlet W11a1 W11a1_globalMinimal

/-- `BSDResolutionClosure W11a1` with `dirichlet` discharged unconditionally. -/
noncomputable def W11a1_bsd_closure_no_dirichlet
    (mellin_matches_LSeries :
      ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
        ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
            K11_lambda11 s =
          LSeries W11a1_dirichlet.coeff s)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (K11_L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (hTors : ∀ P : RationalPoints W11a1, P ∈ ellipticTorsionSubgroup W11a1)
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_reduced W11a1_dirichlet mellin_matches_LSeries
    periodData hPeriod shaData hSha hTors selmerData hShaZero

theorem W11a1_a11 : @frobeniusTraceAtPrime W11a1_int 11 ⟨by norm_num⟩ = 2 := by
  rw [@W11a1_frobeniusTrace_eq_count 11 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_dirichlet_coeff_eleven_pow (k : ℕ) (hk : 1 ≤ k) :
    W11a1_dirichlet.coeff (11 ^ k) = 1 := by
  change hwCoeff W11a1_globalMinimal.minimalCurve W11a1_globalMinimal.badPrimes (11 ^ k) = 1
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [hwCoeff_prime_pow]
  have hbad : 11 ∈ W11a1_globalMinimal.badPrimes := by
    rw [W11a1_globalMinimal_badPrimes]; simp
  have ha11 : ∀ hinst : Fact (Nat.Prime 11),
      ((@frobeniusTraceAtPrime W11a1_globalMinimal.minimalCurve 11 hinst : ℂ) - 1) = 1 := by
    rintro ⟨hp11⟩
    have h : @frobeniusTraceAtPrime W11a1_int 11 ⟨hp11⟩ = 2 := W11a1_a11
    change ((@frobeniusTraceAtPrime W11a1_int 11 ⟨hp11⟩ : ℂ) - 1) = 1
    rw [h]
    norm_num
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          change hwPrimePower W11a1_globalMinimal.minimalCurve
            W11a1_globalMinimal.badPrimes 11 1 = 1
          dsimp [hwPrimePower]
          rw [dif_pos (by norm_num : Nat.Prime 11), if_pos hbad]
          exact ha11 _
      | succ k' =>
          change hwPrimePower W11a1_globalMinimal.minimalCurve
            W11a1_globalMinimal.badPrimes 11 (k' + 2) = 1
          dsimp [hwPrimePower]
          rw [dif_pos (by norm_num : Nat.Prime 11), if_pos hbad, ha11 _, one_mul]
          exact ih (by omega)

end ConstructiveHasseWeilDirichlet

end Imscribing.Millennium.TrilatticeBSD

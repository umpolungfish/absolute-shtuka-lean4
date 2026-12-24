import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional
import Imscribing.Millennium.TrilatticeBSD11a1Analytic

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open Imscribing.Millennium.TrilatticeBSD.Resolution

/-!
# Unconditional `GlobalMinimalModel W11a1` & Rational `2`-Torsion Triviality

1. Proves `W11a1_hasGoodReductionAt` for every prime `p ≠ 11` directly from
   `WeierstrassCurve.minimal ℤ_[p]`, `IsMinimal.val_Δ_maximal`, and
   `PadicInt.isUnit_iff`, constructing `W11a1_globalMinimal : GlobalMinimalModel W11a1`
   with zero hypotheses.
2. Proves `W11a1_two_torsion_trivial`: `E_11a1(ℚ)[2] = 0`, hence
   `¬ 2 ∣ ellipticTorsionOrder W11a1` and `5 ∣ ellipticTorsionOrder W11a1`.
3. Specializes `W11a1_bsd_closure_unconditional_model` directly onto `W11a1_globalMinimal`.
-/

/-! ## Section 1: Unconditional `GlobalMinimalModel W11a1` -/

/-- For every prime `p ∉ badPrimes(W11a1)` (`p ≠ 11`), the local `ℤ_[p]`-minimal
model of `W11a1` has unit discriminant (`‖Δ_min‖ = 1`). -/
theorem W11a1_hasGoodReductionAt
    (p : ℕ) [hp : Fact p.Prime]
    (hpNotBad : p ∉ W11a1_int.Δ.natAbs.primeFactors) :
    HasGoodReductionAt W11a1 p := by
  have hp11 : p ≠ 11 := by
    rw [W11a1_badPrimes] at hpNotBad
    simpa using hpNotBad
  let Wp : WeierstrassCurve ℚ_[p] := W11a1.map (Rat.castHom ℚ_[p])
  have hInt : WeierstrassCurve.IsIntegral ℤ_[p] Wp := W11a1_isIntegral_padic p
  have hNormWp : ‖Wp.Δ‖ = 1 := W11a1_padic_discriminant_norm_eq_one p hp11
  have hWpΔ : Wp.Δ = algebraMap ℤ_[p] ℚ_[p] (-11 : ℤ_[p]) := by
    dsimp [Wp]
    rw [WeierstrassCurve.map_Δ, W11a1_Δ,
      map_neg (Rat.castHom ℚ_[p]), map_ofNat (Rat.castHom ℚ_[p])]
    exact congrArg Neg.neg (map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 11).symm
  have hNormInt11 : ‖(-11 : ℤ_[p])‖ = 1 := by
    have hcoe : ((-11 : ℤ_[p]) : ℚ_[p]) = Wp.Δ := by
      rw [hWpΔ]
      rfl
    simpa [← hcoe] using hNormWp
  have hu11 : IsUnit (-11 : ℤ_[p]) := PadicInt.isUnit_iff.mpr hNormInt11
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hvWp : v Wp.Δ = 1 := by
    rw [hWpΔ]
    have hle : v (algebraMap ℤ_[p] ℚ_[p] (-11 : ℤ_[p])) ≤ 1 :=
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one (-11 : ℤ_[p])
    have hnotlt : ¬ v (algebraMap ℤ_[p] ℚ_[p] (-11 : ℤ_[p])) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (-11 : ℤ_[p])]
      exact IsLocalRing.notMem_maximalIdeal.mpr hu11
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
  have hInvInt : WeierstrassCurve.IsIntegral ℤ_[p] (C₀⁻¹ • (C₀ • Wp)) := by
    rw [inv_smul_smul]
    exact hInt
  have hValAuxLe :
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C₀⁻¹ • (C₀ • Wp)) ≤
        WeierstrassCurve.valuation_Δ_aux ℤ_[p]
          ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • (C₀ • Wp)) := by
    by_contra hlt
    exact hlt (hMax hInvInt (lt_of_not_ge hlt).le)
  rw [inv_smul_smul, one_smul] at hValAuxLe
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] Wp := hInt
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] (C₀ • Wp) := hMinInt
  have hValCoe :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] Wp : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C₀ • Wp) : WithZero (Multiplicative ℤ)) :=
    Subtype.coe_le_coe.mpr hValAuxLe
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) Wp,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) (C₀ • Wp)] at hValCoe
  change v Wp.Δ ≤ v (C₀ • Wp).Δ at hValCoe
  obtain ⟨Wm_int, hWm_eq⟩ := hMinInt.integral
  have hWmΔ : (C₀ • Wp).Δ = algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ := by
    rw [hWm_eq]
    exact WeierstrassCurve.map_Δ Wm_int (algebraMap ℤ_[p] ℚ_[p])
  have hvLe : v (C₀ • Wp).Δ ≤ 1 := by
    rw [hWmΔ]
    exact (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one Wm_int.Δ
  have hvOne : v (algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ) = 1 := by
    rw [← hWmΔ]
    exact le_antisymm hvLe (hvWp ▸ hValCoe)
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

/-- Unconditional global minimal model of `W11a1` (`Y² + Y = X³ - X²`, `Δ = -11`). -/
def W11a1_globalMinimal : GlobalMinimalModel W11a1 where
  minimalCurve := W11a1_int
  changeToMinimal := 1
  is_isomorphic := by
    rw [one_smul]
    exact W11a1_eq_map
  good_outside_discriminant p _ hpNotBad :=
    W11a1_hasGoodReductionAt p hpNotBad

theorem W11a1_globalMinimal_badPrimes :
    W11a1_globalMinimal.badPrimes = {11} :=
  W11a1_badPrimes

/-! ## Section 2: Unconditional Rational `2`-Torsion Triviality on `11a1` -/

/-- `W11a1` has no rational points of order `2`: `(2 : ℕ) • P = 0 → P = 0`. -/
theorem W11a1_two_torsion_trivial (P : RationalPoints W11a1)
    (h2P : (2 : ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | @some x y hns =>
      have hsum : (.some hns : RationalPoints W11a1) + .some hns = 0 := by
        simpa [two_nsmul] using h2P
      have hneg : (.some hns : RationalPoints W11a1) = -(.some hns) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
      have hy : y = -y - 1 := by
        have hy0 := hneg.2
        unfold WeierstrassCurve.Affine.negY at hy0
        simpa [W11a1] using hy0
      have heqn : y ^ 2 + y = x ^ 3 - x ^ 2 := by
        have h1 := hns.1
        rw [WeierstrassCurve.Affine.equation_iff] at h1
        simp only [W11a1] at h1
        linarith
      have h4x : 4 * x ^ 3 - 4 * x ^ 2 + 1 = 0 := by
        have hy2 : y = -(1 / 2 : ℚ) := by linarith
        rw [hy2] at heqn
        linarith
      let n : ℤ := x.num
      let d : ℕ := x.den
      have hd_pos : 0 < d := x.den_pos
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hx_eq : x = (n : ℚ) / (d : ℚ) := (Rat.num_div_den x).symm
      rw [hx_eq] at h4x
      have hQ : (4 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 * (d : ℚ) + (d : ℚ) ^ 3) / (d : ℚ) ^ 3 = 0 := by
        rw [← h4x]
        field_simp [hd_ne]
      have hQnum : 4 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 2 * (d : ℚ) + (d : ℚ) ^ 3 = 0 :=
        (div_eq_zero_iff.mp hQ).resolve_right (pow_ne_zero 3 hd_ne)
      have hZ : 4 * n ^ 3 - 4 * n ^ 2 * (d : ℤ) + (d : ℤ) ^ 3 = 0 := by
        exact_mod_cast hQnum
      have hd3_even : (2 : ℤ) ∣ (d : ℤ) ^ 3 :=
        ⟨2 * (n ^ 2 * (d : ℤ) - n ^ 3), by linarith⟩
      have hd_even : (2 : ℤ) ∣ (d : ℤ) :=
        Int.Prime.dvd_pow' (by norm_num : Nat.Prime 2) hd3_even
      obtain ⟨k, hk⟩ := hd_even
      have hn3_even : (2 : ℤ) ∣ n ^ 3 :=
        ⟨n ^ 2 * k - k ^ 3, by rw [hk] at hZ; linarith⟩
      have hn_even : (2 : ℤ) ∣ n :=
        Int.Prime.dvd_pow' (by norm_num : Nat.Prime 2) hn3_even
      have h2d_nat : 2 ∣ d := Int.natCast_dvd_natCast.mp ⟨k, hk⟩
      have h2n_nat : 2 ∣ n.natAbs := Int.natCast_dvd.mp hn_even
      have hcop : Nat.Coprime n.natAbs d := x.reduced
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2n_nat h2d_nat
      omega

/-- `E_11a1(ℚ)_tors` has trivial `2`-torsion (`¬ 2 ∣ |E_11a1(ℚ)_tors|`). -/
theorem W11a1_torsion_two_not_dvd [Finite (ellipticTorsionSubgroup W11a1)] :
    ¬ 2 ∣ ellipticTorsionOrder W11a1 := by
  intro h2
  letI : Fintype (ellipticTorsionSubgroup W11a1) := Fintype.ofFinite _
  have h2' : 2 ∣ Fintype.card (ellipticTorsionSubgroup W11a1) := by
    simpa [ellipticTorsionOrder, Nat.card_eq_fintype_card] using h2
  obtain ⟨Q, hQ⟩ :=
    exists_prime_addOrderOf_dvd_card 2 h2'
  have h2Q : (2 : ℕ) • Q = 0 := by
    rw [← hQ]
    exact addOrderOf_nsmul_eq_zero Q
  have hQ0 : Q.1 = 0 := W11a1_two_torsion_trivial Q.1 (congrArg Subtype.val h2Q)
  have hQ_eq : Q = 0 := Subtype.ext hQ0
  rw [hQ_eq, addOrderOf_zero] at hQ
  omega

/-- Combined unconditional torsion arithmetic on `11a1`:
`|E_11a1(ℚ)_tors|` is odd and divisible by `5`. -/
theorem W11a1_torsion_odd_and_five_dvd [Finite (ellipticTorsionSubgroup W11a1)] :
    5 ∣ ellipticTorsionOrder W11a1 ∧ ¬ 2 ∣ ellipticTorsionOrder W11a1 :=
  ⟨W11a1_torsion_five_dvd, W11a1_torsion_two_not_dvd⟩

/-! ## Section 3: Unconditional-Model Specialization of `11a1` Closure -/

/-- Specialize `W11a1_bsd_closure_from_kernel` onto the unconditional `W11a1_globalMinimal`. -/
noncomputable def W11a1_bsd_closure_on_globalMinimal
    (m : ModularCuspKernel11a1)
    (hm : m.minimal = W11a1_globalMinimal)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (m.L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (tamagawaData : ∀ p : ℕ, [Fact p.Prime] → LocalTamagawaData W11a1 p)
    (hTam11 : tamagawaValue tamagawaData 11 = 1)
    (torsionFinite : Finite (ellipticTorsionSubgroup W11a1))
    (hTors : ∀ P : RationalPoints W11a1, P ∈ ellipticTorsionSubgroup W11a1)
    (hTorsCard : ellipticTorsionOrder W11a1 = 5)
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_from_kernel m periodData hPeriod shaData hSha tamagawaData hTam11
    torsionFinite hTors hTorsCard (by rw [hm]; exact W11a1_globalMinimal_badPrimes)
    selmerData hShaZero

end Imscribing.Millennium.TrilatticeBSD
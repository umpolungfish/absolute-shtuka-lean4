import Imscribing.Millennium.BSD_AnalyticBase
import Imscribing.Millennium.TrilatticeBSDLeadingTerm
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Kernel Verification of Raw LSeries / Gamma-Pole Obstructions

Regression guard verifying two structural facts without any custom axioms:
1. For every elliptic curve `W / ℚ`, the uncontinued Dirichlet `LSeries` is not
   `LSeriesSummable` at `s = 1 - ε` (`0 < ε < 1 / 2`), hence vanishes identically
   there and admits no `AnalyticLeadingTerm` or `EllipticLeadingTermNormalForm`.
2. Quantifying `Complex.Gamma s * L s = w * (... * Complex.Gamma (2 - s) * L (2 - s))`
   at `s = 0` is uninhabitable whenever `L 2 ≠ 0` because `Complex.Gamma 0 = 0`
   while `Complex.Gamma 2 = 1`.
-/

namespace Imscribing.Millennium.BSDResolution

open Complex Filter Topology
open Imscribing.Millennium.TrilatticeBSD

theorem hasseWeil_not_lSeriesSummable_sub_one
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {m : GlobalMinimalModel W}
    (d : HasseWeilDirichletData W m)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ¬ LSeriesSummable d.coeff ((1 - ε : ℝ) : ℂ) := by
  intro hsum
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hp1 : Summable (fun p : Nat.Primes => ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ)‖) :=
    hnorm.comp_injective Subtype.val_injective
  have hsq_inj : Function.Injective (fun p : Nat.Primes => (p : ℕ) ^ 2) := by
    intro p q hpq
    exact Subtype.ext (Nat.pow_left_injective two_ne_zero hpq)
  have hp2 : Summable (fun p : Nat.Primes => ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2)‖) :=
    hnorm.comp_injective hsq_inj
  have hp12 : Summable (fun p : Nat.Primes =>
      ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ)‖ +
      ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2)‖) :=
    hp1.add hp2
  have h_le : ∀ p : Nat.Primes,
      (if (p : ℕ) ∈ m.badPrimes then (0 : ℝ) else 1 / (p : ℝ)) ≤
        ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ)‖ +
        ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2)‖ := by
    intro p
    by_cases hbad : (p : ℕ) ∈ m.badPrimes
    · simp [hbad]
      positivity
    · simp only [hbad, ↓reduceIte]
      haveI : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
      have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
      have hp_ge1 : (1 : ℝ) ≤ (p : ℕ) := Nat.one_le_cast.mpr p.prop.one_le
      set a : ℤ := frobeniusTraceAtPrime m.minimalCurve (p : ℕ)
      have hcp : d.coeff (p : ℕ) = (a : ℂ) := d.coeff_good_prime (p : ℕ) hbad
      have hcp2 : d.coeff ((p : ℕ) ^ 2) = (a : ℂ) ^ 2 - ((p : ℕ) : ℂ) := by
        simpa [hcp, d.coeff_one, pow_one, pow_zero, sq] using
          d.coeff_good_prime_power (p : ℕ) hbad 2 le_rfl
      have ht1 : ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ)‖ =
          |(a : ℝ)| / (p : ℝ) ^ (1 - ε) := by
        rw [LSeries.term_of_ne_zero p.prop.ne_zero, hcp, norm_div]
        have hnum : ‖(a : ℂ)‖ = |(a : ℝ)| := by
          have : (a : ℂ) = ((a : ℝ) : ℂ) := by norm_cast
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        have hcpow : ((p : ℕ) : ℂ) ^ ((1 - ε : ℝ) : ℂ) = (((p : ℝ) ^ (1 - ε) : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_cpow (x := (p : ℝ)) hp_pos.le (1 - ε)).symm
        have hden : ‖((p : ℕ) : ℂ) ^ ((1 - ε : ℝ) : ℂ)‖ = (p : ℝ) ^ (1 - ε) := by
          rw [hcpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp_pos.le _)]
        rw [hnum, hden]
      have ht2 : ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2)‖ =
          |(a : ℝ) ^ 2 - (p : ℝ)| / (p : ℝ) ^ (2 - 2 * ε) := by
        have hp2_ne : (p : ℕ) ^ 2 ≠ 0 := pow_ne_zero 2 p.prop.ne_zero
        rw [LSeries.term_of_ne_zero hp2_ne, hcp2, norm_div]
        have hnum : ‖(a : ℂ) ^ 2 - ((p : ℕ) : ℂ)‖ = |(a : ℝ) ^ 2 - (p : ℝ)| := by
          have : (a : ℂ) ^ 2 - ((p : ℕ) : ℂ) = (((a : ℝ) ^ 2 - (p : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        have hden : ‖(((p : ℕ) ^ 2 : ℕ) : ℂ) ^ ((1 - ε : ℝ) : ℂ)‖ = (p : ℝ) ^ (2 - 2 * ε) := by
          have hpow : ((((p : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 - ε)) = (p : ℝ) ^ (2 - 2 * ε) := by
            push_cast
            rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
            ring_nf
          have hcpow : ((((p : ℕ) ^ 2 : ℕ) : ℂ) ^ ((1 - ε : ℝ) : ℂ)) =
              (((((p : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 - ε) : ℝ) : ℂ) := by
            have hcast : ((((p : ℕ) ^ 2 : ℕ) : ℝ) : ℂ) = (((p : ℕ) ^ 2 : ℕ) : ℂ) := by push_cast; rfl
            rw [← hcast]
            exact (Complex.ofReal_cpow (x := (((p : ℕ) ^ 2 : ℕ) : ℝ)) (Nat.cast_nonneg _) (1 - ε)).symm
          rw [hcpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow]
        rw [hnum, hden]
      by_cases ha : a = 0
      · have h2 : 1 / (p : ℝ) ≤ ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2)‖ := by
          rw [ht2, ha]
          simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_sub, abs_neg, abs_of_pos hp_pos]
          have h12ε : 1 - 2 * ε ≤ 1 := by linarith
          have hrpow : (p : ℝ) ^ (1 - 2 * ε) ≤ (p : ℝ) := by
            calc (p : ℝ) ^ (1 - 2 * ε) ≤ (p : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hp_ge1 h12ε
              _ = (p : ℝ) := Real.rpow_one (p : ℝ)
          have hmul : (p : ℝ) ^ (2 - 2 * ε) = (p : ℝ) * (p : ℝ) ^ (1 - 2 * ε) := by
            have : (2 - 2 * ε : ℝ) = 1 + (1 - 2 * ε) := by ring
            rw [this, Real.rpow_add hp_pos, Real.rpow_one]
          rw [hmul, div_mul_eq_div_div, div_self hp_pos.ne']
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp_pos _) hrpow
        linarith [norm_nonneg (LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ))]
      · have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
          have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
          exact_mod_cast this
        have h1 : 1 / (p : ℝ) ≤ ‖LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) (p : ℕ)‖ := by
          rw [ht1]
          have hrpow : (p : ℝ) ^ (1 - ε) ≤ (p : ℝ) := by
            calc (p : ℝ) ^ (1 - ε) ≤ (p : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
              _ = (p : ℝ) := Real.rpow_one (p : ℝ)
          calc 1 / (p : ℝ) ≤ 1 / (p : ℝ) ^ (1 - ε) :=
                one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp_pos _) hrpow
            _ ≤ |(a : ℝ)| / (p : ℝ) ^ (1 - ε) :=
                div_le_div_of_nonneg_right ha1 (Real.rpow_nonneg hp_pos.le _)
        linarith [norm_nonneg (LSeries.term d.coeff ((1 - ε : ℝ) : ℂ) ((p : ℕ) ^ 2))]
  have hsum_good : Summable (fun p : Nat.Primes =>
      if (p : ℕ) ∈ m.badPrimes then (0 : ℝ) else 1 / (p : ℝ)) :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) h_le hp12
  have hbad : Summable (fun p : Nat.Primes =>
      if (p : ℕ) ∈ m.badPrimes then 1 / (p : ℝ) else (0 : ℝ)) := by
    refine summable_of_ne_finset_zero (s := m.badPrimes.subtype Nat.Prime) ?_
    intro p hp
    rw [Finset.mem_subtype] at hp
    simp [hp]
  have hprimes : Summable (fun p : Nat.Primes => 1 / (p : ℝ)) := by
    have heq : (fun p : Nat.Primes => 1 / (p : ℝ)) =
        (fun p : Nat.Primes => (if (p : ℕ) ∈ m.badPrimes then (0 : ℝ) else 1 / (p : ℝ)) +
          (if (p : ℕ) ∈ m.badPrimes then 1 / (p : ℝ) else (0 : ℝ))) := by
      ext p
      by_cases h : (p : ℕ) ∈ m.badPrimes <;> simp [h]
    rw [heq]
    exact hsum_good.add hbad
  exact Nat.Primes.not_summable_one_div hprimes

theorem empty_analyticLeadingTerm_raw_LSeries
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ) :
    IsEmpty (Imscribing.Millennium.TrilatticeBSD.LeadingTerm.AnalyticLeadingTerm
      (rawHasseWeilLSeries W) 1 r) := by
  refine ⟨fun alt => ?_⟩
  set m := Classical.choice (exists_globalMinimalModel W)
  set d := unconditionalHasseWeilDirichlet W m
  let δ : ℝ := min alt.radius (1 / 2)
  have hδ : 0 < δ := lt_min alt.radius_pos (by norm_num)
  let zSeq : ℕ → ℂ := fun n => -((δ / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hz_norm : ∀ n : ℕ, ‖zSeq n‖ < alt.radius := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [zSeq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_pos hδ hn).le]
    calc δ / ((n : ℝ) + 2) < δ := div_lt_self hδ (by linarith)
      _ ≤ alt.radius := min_le_left _ _
  have hL_zero : ∀ n : ℕ, rawHasseWeilLSeries W (1 + zSeq n) = 0 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε₀ : 0 < δ / ((n : ℝ) + 2) := div_pos hδ hn
    have hε₁ : δ / ((n : ℝ) + 2) < 1 / 2 :=
      lt_of_lt_of_le (div_lt_self hδ (by linarith)) (min_le_right _ _)
    have heq : (1 : ℂ) + zSeq n = ((1 - δ / ((n : ℝ) + 2) : ℝ) : ℂ) := by
      simp only [zSeq]
      push_cast
      ring
    rw [rawHasseWeilLSeries, heq]
    exact tsum_eq_zero_of_not_summable (hasseWeil_not_lSeriesSummable_sub_one d hε₀ hε₁)
  have hvanish : ∀ n : ℕ, alt.leadingCoefficient + zSeq n * alt.remainder (zSeq n) = 0 := by
    intro n
    have hexp := alt.leading_expansion (zSeq n) (hz_norm n)
    rw [hL_zero n] at hexp
    have hz_ne : zSeq n ≠ 0 := by
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity)
      dsimp [zSeq]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')
    exact (mul_eq_zero.mp hexp.symm).resolve_left (pow_ne_zero r hz_ne)
  have hz_tend : Tendsto zSeq atTop (nhds 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
    have hreal : Tendsto (fun n : ℕ => -(δ / ((n : ℝ) + 2))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop ht).neg
    convert (Complex.continuous_ofReal.tendsto 0).comp hreal using 1
    ext n
    simp [zSeq]
  have hlim : Tendsto (fun n => alt.leadingCoefficient + zSeq n * alt.remainder (zSeq n))
      atTop (nhds alt.leadingCoefficient) := by
    have hr := alt.remainder_continuous.tendsto.comp hz_tend
    simpa using tendsto_const_nhds.add (hz_tend.mul hr)
  have hzero : alt.leadingCoefficient = 0 :=
    tendsto_nhds_unique hlim (by simp [hvanish, tendsto_const_nhds])
  exact alt.leadingCoefficient_ne_zero hzero

theorem empty_ellipticLeadingTermNormalForm_raw_LSeries
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (m : GlobalMinimalModel W) (r : ℕ) (a : ℂ) :
    IsEmpty (EllipticLeadingTermNormalForm W m (rawHasseWeilLSeries W) r a) := by
  refine ⟨fun nf => ?_⟩
  let alt : Imscribing.Millennium.TrilatticeBSD.LeadingTerm.AnalyticLeadingTerm (rawHasseWeilLSeries W) 1 r :=
    { leadingCoefficient := a
      remainder := nf.remainder
      remainder_continuous := nf.remainder_continuous.continuousAt
      radius := 1
      radius_pos := zero_lt_one
      leading_expansion := fun z _ => nf.expansion z
      leadingCoefficient_ne_zero := nf.leading_ne_zero }
  exact (empty_analyticLeadingTerm_raw_LSeries W r).false alt

theorem empty_naiveGammaFunctionalEq_of_L2_ne_zero
    {L : ℂ → ℂ} {conductor : ℕ} (hcond : 0 < conductor)
    {rootNumber : ℂ} (hroot : rootNumber ≠ 0) (hL2 : L 2 ≠ 0) :
    ¬ (∀ s : ℂ,
      (conductor : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s * L s =
        rootNumber *
          ((conductor : ℂ) ^ ((2 - s) / 2) * (2 * Real.pi : ℂ) ^ (-(2 - s)) *
            Complex.Gamma (2 - s) * L (2 - s))) := by
  intro hfe
  have h0 := hfe 0
  simp only [Complex.Gamma_zero, mul_zero, zero_mul, sub_zero] at h0
  have hcond_ne : (conductor : ℂ) ^ ((2 : ℂ) / 2) ≠ 0 := by
    have : (2 : ℂ) / 2 = 1 := by norm_num
    rw [this, Complex.cpow_one]
    exact Nat.cast_ne_zero.mpr hcond.ne'
  have h2pi_ne : (2 * Real.pi : ℂ) ^ (-(2 : ℂ)) ≠ 0 := by
    have hbase : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [Complex.cpow_def_of_ne_zero hbase]
    exact Complex.exp_ne_zero _
  have hGamma2 : Complex.Gamma (2 : ℂ) = 1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  rw [hGamma2, mul_one] at h0
  have hprod_ne : rootNumber * ((conductor : ℂ) ^ ((2 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(2 : ℂ)) * L 2) ≠ 0 :=
    mul_ne_zero hroot (mul_ne_zero (mul_ne_zero hcond_ne h2pi_ne) hL2)
  exact hprod_ne h0.symm

end Imscribing.Millennium.BSDResolution

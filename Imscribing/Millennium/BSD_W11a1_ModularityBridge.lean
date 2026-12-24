import Imscribing.Millennium.BSD_AnalyticBase
import Imscribing.Millennium.BSD_W11a1_Modularity
import Imscribing.Millennium.BSD_W11a1_HeckeBase
import Mathlib.Data.Nat.Factorization.Basic

/-!
# W11a1 Modularity & Eichler-Shimura Structural Bridge

1. Constructs `ModularContinuationData W11a1` (with `L := K11_L11`,
   `completedL := K11_lambda11`, `conductor := 11`, `rootNumber := 1`) from a
   Dirichlet coefficient match on `exists_globalMinimalModel W11a1`.
2. Reduces `W11a1_eichler_shimura : ∀ n, (c11 n : ℂ) = W11a1_dirichlet.coeff n`
   axiom-free and sorry-free to:
   - Hecke multiplicativity on `c11`,
   - good-prime `T_p` recurrence on `c11`,
   - `p = 11` bad-prime power match,
   - prime trace congruence `c11 p = frobeniusTraceAtPrime W11a1_int p` for `p ≠ 11`
     (already proved for `p ∈ {2, 3, 5, 7}` in `c11_matches_W11a1_small_primes`).
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Complex

noncomputable def W11a1_modularContinuation_of_coeff_eq
    (hES : ∀ n : ℕ, (c11 n : ℂ) =
      (unconditionalHasseWeilDirichlet W11a1
        (Classical.choice (exists_globalMinimalModel W11a1))).coeff n) :
    Imscribing.Millennium.BSDResolution.ModularContinuationData W11a1 where
  L := K11_L11
  entire := K11_L11_entire
  matches_LSeries := by
    intro s hs
    have hL : K11_L11 s = LSeries (fun n => (c11 n : ℂ)) s := by
      simpa [K11_L11] using K11_L11_eq_LSeries hs
    rw [hL]
    congr 1
    funext n
    exact hES n
  conductor := 11
  conductor_pos := by norm_num
  rootNumber := 1
  rootNumber_sq := Or.inl rfl
  completedL := K11_lambda11
  completedL_entire := K11_lambda11_entire
  completedL_eq := by
    intro s hs
    have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (fun m hm => by
      have hre := congrArg Complex.re hm
      simp at hre
      linarith)
    have h11_ne : ((11 : ℝ) : ℂ) ≠ 0 := by norm_num
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
    have hsq11_pos : 0 < √(11 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hq_pos : 0 < 2 * Real.pi / √(11 : ℝ) := div_pos h2pi_pos hsq11_pos
    have hq_ne : ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hlog_eq : Real.log (2 * Real.pi / √(11 : ℝ)) = Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 11 := by
      rw [Real.log_div h2pi_pos.ne' hsq11_pos.ne', Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    have hexp_pref :
        (11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) *
          ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s = 1 := by
      have h11_c : (11 : ℂ) = ((11 : ℝ) : ℂ) := by norm_num
      rw [h11_c, Complex.cpow_def_of_ne_zero h11_ne,
          Complex.cpow_def_of_ne_zero h2pi_ne,
          Complex.cpow_def_of_ne_zero hq_ne]
      rw [← Complex.ofReal_log (by norm_num),
          ← Complex.ofReal_log h2pi_pos.le,
          ← Complex.ofReal_log hq_pos.le]
      rw [← Complex.exp_add, ← Complex.exp_add, hlog_eq]
      have hzero : (Real.log 11 : ℂ) * (s / 2) + (Real.log (2 * Real.pi) : ℂ) * (-s) +
          ((Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 11 : ℝ) : ℂ) * s = 0 := by
        push_cast
        ring
      rw [hzero, Complex.exp_zero]
    have hc2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    dsimp [K11_L11]
    rw [hc2pi]
    calc K11_lambda11 s
        = 1 * K11_lambda11 s := (one_mul _).symm
      _ = ((11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) *
            ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s) * K11_lambda11 s := by
          rw [hexp_pref]
      _ = (11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            (((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s / Complex.Gamma s * K11_lambda11 s) := by
          field_simp [hΓ]
  functional_equation := by
    intro s
    simpa using K11_lambda11_functional_equation s

theorem W11a1_eichler_shimura_of_hecke_and_congruence
    (h_mult : ∀ m n : ℕ, m.Coprime n → c11 (m * n) = c11 m * c11 n)
    (h_rec : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → ∀ k : ℕ, 2 ≤ k →
      c11 (p ^ k) = c11 p * c11 (p ^ (k - 1)) - (p : ℤ) * c11 (p ^ (k - 2)))
    (h_bad : ∀ k : ℕ, 1 ≤ k → (c11 (11 ^ k) : ℂ) = W11a1_dirichlet.coeff (11 ^ k))
    (h_prime : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [c11_zero, W11a1_dirichlet.coeff_zero]
    | 1 =>
      simp [c11_one, W11a1_dirichlet.coeff_one]
    | n + 2 =>
      set m := n + 2
      have hm_ne : m ≠ 0 := by omega
      let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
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
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm_ne).pow_left k
      by_cases hb1 : b = 1
      · have hma : m = p ^ k := by
          have : m = a := by rw [← hab, hb1, mul_one]
          exact this
        rw [hma]
        by_cases hp11 : p = 11
        · rw [hp11]
          exact h_bad k hk
        · have hp_not_bad : p ∉ W11a1_globalMinimal.badPrimes := by
            rw [W11a1_globalMinimal_badPrimes, Finset.mem_singleton]
            exact hp11
          rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
          · rw [← hk1, pow_one]
            rw [W11a1_dirichlet.coeff_good_prime p hp_not_bad]
            exact_mod_cast h_prime p hp11
          · have hk2' : 2 ≤ k := hk2
            have hpk1_lt : p ^ (k - 1) < m := by
              rw [hma]
              exact Nat.pow_lt_pow_right hp.one_lt (by omega)
            have hpk2_lt : p ^ (k - 2) < m := by
              rw [hma]
              exact Nat.pow_lt_pow_right hp.one_lt (by omega)
            have hp_lt : p < m := by
              have hk1' : 1 < k := by omega
              rw [hma]
              calc p = p ^ 1 := (pow_one p).symm
                _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt hk1'
            have h1 := ih p hp_lt
            have h2 := ih (p ^ (k - 1)) hpk1_lt
            have h3 := ih (p ^ (k - 2)) hpk2_lt
            rw [W11a1_dirichlet.coeff_good_prime_power p hp_not_bad k hk2']
            have hc := h_rec p hp11 k hk2'
            have hc_c : (c11 (p ^ k) : ℂ) =
                (c11 p : ℂ) * (c11 (p ^ (k - 1)) : ℂ) - (p : ℂ) * (c11 (p ^ (k - 2)) : ℂ) := by
              exact_mod_cast hc
            rw [hc_c, h1, h2, h3]
      · have hb_gt1 : 1 < b := by omega
        have ha_lt : a < m := by
          rw [← hab]
          exact lt_mul_of_one_lt_right ha_pos hb_gt1
        have hb_lt : b < m := by
          rw [← hab]
          exact lt_mul_of_one_lt_left hb_pos ha_gt1
        rw [← hab]
        have hc_mul : (c11 (a * b) : ℂ) = (c11 a : ℂ) * (c11 b : ℂ) := by
          exact_mod_cast h_mult a b hcop
        rw [hc_mul, W11a1_dirichlet.coeff_mul_coprime a b hcop, ih a ha_lt, ih b hb_lt]

theorem W11a1_eichler_shimura_of_prime_congruence
    (h_prime : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n :=
  W11a1_eichler_shimura_of_hecke_and_congruence
    c11_mul_coprime
    (fun p _ hp11 k hk => c11_good_prime_rec p hp11 k hk)
    (fun k hk => by
      rw [c11_eleven_pow k hk, W11a1_dirichlet_coeff_eleven_pow k hk]
      norm_num)
    h_prime

theorem prime_congruence_of_eichler_shimura
    (hES : ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n) :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p := by
  intro p hp hp11
  have hp_not_bad : p ∉ W11a1_globalMinimal.badPrimes := by
    rw [W11a1_globalMinimal_badPrimes, Finset.mem_singleton]
    exact hp11
  have h1 : (c11 p : ℂ) = W11a1_dirichlet.coeff p := hES p
  rw [W11a1_dirichlet.coeff_good_prime p hp_not_bad] at h1
  exact Int.cast_injective h1

theorem W11a1_eichler_shimura_iff_prime_congruence :
    (∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n) ↔
      (∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
        c11 p = frobeniusTraceAtPrime W11a1_int p) :=
  ⟨prime_congruence_of_eichler_shimura, W11a1_eichler_shimura_of_prime_congruence⟩

theorem c11_eq_frobeniusTrace_two : c11 2 = frobeniusTraceAtPrime W11a1_int 2 :=
  c11_matches_W11a1_small_primes.1

theorem c11_eq_frobeniusTrace_three : c11 3 = frobeniusTraceAtPrime W11a1_int 3 :=
  c11_matches_W11a1_small_primes.2.1

theorem c11_eq_frobeniusTrace_five :
    c11 5 = @frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ :=
  c11_matches_W11a1_small_primes.2.2.1

theorem c11_eq_frobeniusTrace_seven :
    c11 7 = @frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ :=
  c11_matches_W11a1_small_primes.2.2.2

noncomputable def W11a1_closed_of_prime_congruence
    (h_prime : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p) :
    Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_no_dirichlet
    (W11a1_mellin_matches_LSeries_of_coeff_eq
      (W11a1_eichler_shimura_of_prime_congruence h_prime))
    W11a1_realPeriodData W11a1_realPeriod_eq
    W11a1_shaData W11a1_shaCard
    (fun P => W11a3_all_torsion P)
    W11a1_selmerData rfl

theorem W11a1_master_bsd_of_prime_congruence
    (h_prime : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p) :
    (W11a1_closed_of_prime_congruence h_prime).arithmeticRank = 0 ∧
    (W11a1_closed_of_prime_congruence h_prime).analyticOrderAtOne = 0 ∧
    (W11a1_closed_of_prime_congruence h_prime).witness.leadingCoeff =
      Complex.ofReal
        (W11a1_closed_of_prime_congruence h_prime).witness.invariants.toBSDArithmeticFactors.arithmeticVolume :=
  ⟨rfl, rfl, (W11a1_closed_of_prime_congruence h_prime).leading_coefficient_identity.1⟩

/-! ### Part 5: Optimal Model X₀(11), Frobenius Traces, and Eichler-Shimura Uniqueness -/

/-- Integral Weierstrass model of the optimal curve `X₀(11)`. -/
def W11a1_optimal_int : WeierstrassCurve ℤ :=
  ⟨0, -1, 1, -10, -20⟩

theorem W11a1_optimal_int_eq :
    W11a1_optimal = W11a1_optimal_int.map (Int.castRingHom ℚ) := by
  ext <;> simp [W11a1_optimal, W11a1_optimal_int, WeierstrassCurve.map]

/-- Point condition for `W11a1_optimal_int` modulo `p`. -/
def isW11a1OptimalPointMod (p : ℕ) (xy : ZMod p × ZMod p) : Bool :=
  decide (xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2 - 10 * xy.1 - 20) &&
  decide (3 * xy.1 ^ 2 - 2 * xy.1 - 10 ≠ 0 ∨ 2 * xy.2 + 1 ≠ 0)

/-- Computable affine `𝔽_p`-point count of `W11a1_optimal_int` requiring only `[NeZero p]`. -/
def w11a1OptimalPointCountMod (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p => isW11a1OptimalPointMod p xy = true)).card

theorem W11a1_optimal_nonsingular_mod_iff (p : ℕ) (x y : ZMod p) :
    (W11a1_optimal_int.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔
      isW11a1OptimalPointMod p (x, y) = true := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp [isW11a1OptimalPointMod, W11a1_optimal_int]
  constructor
  · rintro ⟨heq, hns⟩
    refine ⟨by linear_combination heq, ?_⟩
    rcases hns with hx | hy
    · left; intro h; apply hx; first | linear_combination h | linear_combination -h
    · right; intro h; apply hy; first | linear_combination h | linear_combination -h
  · rintro ⟨heq, hns⟩
    refine ⟨by linear_combination heq, ?_⟩
    rcases hns with hx | hy
    · left; intro h; apply hx; first | linear_combination h | linear_combination -h
    · right; intro h; apply hy; first | linear_combination h | linear_combination -h

/-- Modulo `p` points of `W11a1_optimal_int` are in bijection with `Option` of good affine pairs. -/
noncomputable def W11a1OptimalModPointsEquiv (p : ℕ) [Fact p.Prime] :
    (W11a1_optimal_int.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p // isW11a1OptimalPointMod p xy = true } where
  toFun
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨(x, y), (W11a1_optimal_nonsingular_mod_iff p x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ => .some (x := x) (y := y) ((W11a1_optimal_nonsingular_mod_iff p x y).mpr h)
  left_inv P := by cases P <;> rfl
  right_inv
    | none => rfl
    | some ⟨(_, _), _⟩ => rfl

theorem W11a1_optimal_frobeniusTrace_eq_count (p : ℕ) [NeZero p] [Fact p.Prime] :
    frobeniusTraceAtPrime W11a1_optimal_int p =
      (p : ℤ) + 1 - (1 + (w11a1OptimalPointCountMod p : ℤ)) := by
  unfold frobeniusTraceAtPrime w11a1OptimalPointCountMod
  have hcard :
      Nat.card (W11a1_optimal_int.map (Int.castRingHom (ZMod p))).toAffine.Point =
        1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => isW11a1OptimalPointMod p xy = true)).card := by
    rw [Nat.card_congr (W11a1OptimalModPointsEquiv p), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_subtype, add_comm]
    first
    | done
    | exact congrArg (1 + ·) (by congr 1; apply Subsingleton.elim)
  rw [hcard]
  push_cast
  ring

theorem W11a1_optimal_a2 : frobeniusTraceAtPrime W11a1_optimal_int 2 = -2 := by
  rw [W11a1_optimal_frobeniusTrace_eq_count 2]
  decide

theorem W11a1_optimal_a3 : frobeniusTraceAtPrime W11a1_optimal_int 3 = -1 := by
  rw [W11a1_optimal_frobeniusTrace_eq_count 3]
  decide

theorem W11a1_optimal_a5 : @frobeniusTraceAtPrime W11a1_optimal_int 5 ⟨by norm_num⟩ = 1 := by
  rw [@W11a1_optimal_frobeniusTrace_eq_count 5 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_optimal_a7 : @frobeniusTraceAtPrime W11a1_optimal_int 7 ⟨by norm_num⟩ = -2 := by
  rw [@W11a1_optimal_frobeniusTrace_eq_count 7 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_optimal_traces_match_W11a1 :
    frobeniusTraceAtPrime W11a1_optimal_int 2 = frobeniusTraceAtPrime W11a1_int 2 ∧
    frobeniusTraceAtPrime W11a1_optimal_int 3 = frobeniusTraceAtPrime W11a1_int 3 ∧
    @frobeniusTraceAtPrime W11a1_optimal_int 5 ⟨by norm_num⟩ =
      @frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ ∧
    @frobeniusTraceAtPrime W11a1_optimal_int 7 ⟨by norm_num⟩ =
      @frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ := by
  rw [W11a1_optimal_a2, W11a1_optimal_a3, W11a1_optimal_a5, W11a1_optimal_a7]
  rw [W11a1_a2, W11a1_a3, W11a1_a5, W11a1_a7]
  exact ⟨rfl, rfl, rfl, rfl⟩

section
open scoped UpperHalfPlane MatrixGroups

/-- **Eichler-Shimura Modularity Characterization**:
Any normalized ($a(1) = 1$) holomorphic weight-2 cusp form `g` for `Γ₀(11)`
satisfying the Fricke involution coincides identically with `f₁₁`. -/
theorem eichler_shimura_cusp_form_unique
    (g : ℍ → ℂ) (gC : ℂ → ℂ)
    (hgC_eq : ∀ z : ℍ, gC (z : ℂ) = g z)
    (hgC_diff : DifferentiableOn ℂ gC {w : ℂ | 0 < w.im})
    (hg_Gamma0 : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      g ((γ : SL(2, ℤ)) • z) = slDenom (γ : SL(2, ℤ)) z ^ 2 * g z)
    (hg_S : ∀ (z : ℍ),
      g (ModularGroup.S • z) = -(1 / 11 : ℂ) * (z : ℂ) ^ 2 * g (heckeDivPt 11 0 z))
    (a : ℕ → ℂ) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤ A * r ^ n)
    (h_hasSum : ∀ z : ℍ, HasSum (fun n => a n * (qOf (z : ℂ)) ^ n) (g z)) :
    ∀ z : ℍ, g z = f11 z := by
  intro z
  have h := gamma0_11_cusp_form_unique g gC hgC_eq hgC_diff hg_Gamma0 hg_S a ha0 hA hr hbd h_hasSum z
  rw [h, ha1, one_mul]

end

end Imscribing.Millennium.TrilatticeBSD

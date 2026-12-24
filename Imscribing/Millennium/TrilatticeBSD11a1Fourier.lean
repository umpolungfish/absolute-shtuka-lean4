import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDCoreProofs

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups
open Filter Topology MeasureTheory

/-!
# Unconditional Fourier Expansion, Weight-2 Bound, and Mellin = LSeries for `K₁₁`

1. Formalizes the exact stabilized `q`-expansion coefficients `c11 : ℕ → ℤ` of
   `f₁₁(τ) = η(τ)² η(11τ)²` via polynomial truncation stabilization (`poly11`).
2. Proves locally uniform convergence on the unit disc `Metric.ball 0 1`,
   `HasSum (fun n => (c11 n : ℂ) * q ^ n) (F11 q)`, and `K11_hasSum`.
3. Proves the full `SL(2, ℤ)` transformation law
   `η(γ • z) ^ 24 = (denom γ z) ^ 12 * η z ^ 24` via `eta_sq_inv_pure_imag`,
   identity-principle continuation on `ℍₒ`, and `SpecialLinearGroup.SL2Z_generators`,
   yielding the global weight-2 cusp bound `z.im * ‖f11 z‖ ≤ M`.
4. Proves Parseval + Cauchy–Schwarz partial-sum growth
   `∑ k ∈ Icc 1 n, ‖(c11 k : ℂ)‖ = O(n ^ (3 / 2))` and discharges
   `K11_L11 s = LSeries (fun n => (c11 n : ℂ)) s` for all `3 / 2 < s.re`.
-/

/-! ## Section 1: Exact Stabilized `q`-Expansion Coefficients `c11` -/

/-- Truncated product polynomial `X · (∏_{k<N} (1 - X^(k+1)))² · (∏_{k<N} (1 - X^(11(k+1))))²`. -/
def poly11 (N : ℕ) : Polynomial ℤ :=
  Polynomial.X *
    (∏ k ∈ Finset.range N, (1 - Polynomial.X ^ (k + 1))) ^ 2 *
    (∏ k ∈ Finset.range N, (1 - Polynomial.X ^ (11 * (k + 1)))) ^ 2

/-- The `n`-th Fourier coefficient `c₁₁(n)` of `η(τ)² η(11τ)²`. -/
def c11 (n : ℕ) : ℤ :=
  (poly11 n).coeff n

private lemma poly_mul_one_sub_X_pow_coeff {P : Polynomial ℤ} {k m : ℕ} (hkm : k < m) :
    (P * (1 - Polynomial.X ^ m)).coeff k = P.coeff k := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul]
  have h0 : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx2 : x.2 ≤ k := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left _ _
    rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  rw [h0, sub_zero]

private lemma poly11_succ (N : ℕ) :
    poly11 (N + 1) =
      poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
        (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
  dsimp [poly11]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

theorem poly11_coeff_eq_c11 {N k : ℕ} (hk : k ≤ N) :
    (poly11 N).coeff k = c11 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc, poly11_succ]
      have h1 : k < k + d + 1 := by omega
      have h11 : k < 11 * (k + d + 1) := by omega
      rw [poly_mul_one_sub_X_pow_coeff h11,
          poly_mul_one_sub_X_pow_coeff h11,
          poly_mul_one_sub_X_pow_coeff h1,
          poly_mul_one_sub_X_pow_coeff h1]
      exact ih (by omega)

theorem c11_zero : c11 0 = 0 := by
  dsimp [c11, poly11]
  simp

theorem c11_one : c11 1 = 1 := by
  dsimp [c11, poly11]
  rw [mul_assoc, Polynomial.coeff_X_mul]
  simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Finset.prod_range_one]
  norm_num

/-! ## Section 2: Holomorphic Infinite Product on the Unit Disc & `K11_hasSum` -/

/-- The eta-product function in the `q`-coordinate on `Metric.ball (0 : ℂ) 1`. -/
def F11 (q : ℂ) : ℂ :=
  q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * (∏' n : ℕ, (1 - q ^ (11 * (n + 1)))) ^ 2

/-- Polynomial partial approximations of `F11` over `ℂ`. -/
def F11_partial (N : ℕ) (q : ℂ) : ℂ :=
  ((poly11 N).map (Int.castRingHom ℂ)).eval q

private lemma F11_partial_eq (N : ℕ) (q : ℂ) :
    F11_partial N q =
      q * (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) ^ 2 *
        (∏ k ∈ Finset.range N, (1 - q ^ (11 * (k + 1)))) ^ 2 := by
  dsimp [F11_partial, poly11]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

private lemma tendstoUniformlyOn_prod_one_sub_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ)
    (hm : 1 ≤ m) :
    TendstoUniformlyOn
      (fun N : ℕ => fun q : ℂ => ∏ k ∈ Finset.range N, (1 - q ^ (m * (k + 1))))
      (fun q : ℂ => ∏' k : ℕ, (1 - q ^ (m * (k + 1))))
      atTop (Metric.closedBall (0 : ℂ) r) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
  have hu : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left r |>.congr (fun n => by ring)
  have hbd : ∀ᶠ n in atTop, ∀ q ∈ Metric.closedBall (0 : ℂ) r,
      ‖-(q ^ (m * (n + 1)))‖ ≤ r ^ (n + 1) := by
    refine Eventually.of_forall fun n q hq => ?_
    have hq_le : ‖q‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    have hpow_le : ‖q‖ ^ (m * (n + 1)) ≤ ‖q‖ ^ (n + 1) := by
      rcases eq_or_ne ‖q‖ 0 with h0 | h0
      · simp [h0, Nat.ne_of_gt (Nat.succ_pos n), Nat.ne_of_gt (Nat.mul_pos hm (Nat.succ_pos n))]
      · exact pow_le_pow_of_le_one (norm_nonneg _) (hq_le.trans hr1.le) (Nat.le_mul_of_pos_left _ hm)
    calc
      ‖-(q ^ (m * (n + 1)))‖ = ‖q‖ ^ (m * (n + 1)) := by rw [norm_neg, norm_pow]
      _ ≤ ‖q‖ ^ (n + 1) := hpow_le
      _ ≤ r ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hq_le _
  have hcts : ∀ n : ℕ, ContinuousOn (fun q : ℂ => -(q ^ (m * (n + 1)))) (Metric.closedBall 0 r) :=
    fun n => by fun_prop
  have hp := Summable.hasProdUniformlyOn_nat_one_add hK hu hbd hcts
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hp
  simp_rw [sub_eq_add_neg]
  rw [Metric.tendstoUniformlyOn_iff] at hp ⊢
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hp ε hε)
  refine Filter.eventually_atTop.mpr ⟨S.sup id + 1, fun N hN q hq => ?_⟩
  refine hS (Finset.range N) (fun k hk => Finset.mem_range.mpr ?_) q hq
  exact lt_of_le_of_lt (Finset.le_sup (f := id) hk) hN

private lemma F11_tendstoLocallyUniformlyOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TendstoLocallyUniformlyOn F11_partial F11 atTop (Metric.ball (0 : ℂ) r) := by
  have ht1 : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)))
      (fun q : ℂ => ∏' k : ℕ, (1 - q ^ (k + 1))) atTop (Metric.ball (0 : ℂ) r) := by
    have h1 := tendstoUniformlyOn_prod_one_sub_pow hr0 hr1 1 le_rfl
    simpa only [one_mul] using (h1.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have ht11 : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => ∏ k ∈ Finset.range N, (1 - q ^ (11 * (k + 1))))
      (fun q : ℂ => ∏' k : ℕ, (1 - q ^ (11 * (k + 1)))) atTop (Metric.ball (0 : ℂ) r) :=
    ((tendstoUniformlyOn_prod_one_sub_pow hr0 hr1 11 (by norm_num)).mono
      Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hc1 : ContinuousOn (fun q : ℂ => ∏' k : ℕ, (1 - q ^ (k + 1))) (Metric.ball (0 : ℂ) r) :=
    ht1.continuousOn (Eventually.of_forall fun N => by fun_prop).frequently
  have hc11 : ContinuousOn (fun q : ℂ => ∏' k : ℕ, (1 - q ^ (11 * (k + 1)))) (Metric.ball (0 : ℂ) r) :=
    ht11.continuousOn (Eventually.of_forall fun N => by fun_prop).frequently
  have ht1_sq : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) ^ 2)
      (fun q : ℂ => (∏' k : ℕ, (1 - q ^ (k + 1))) ^ 2) atTop (Metric.ball (0 : ℂ) r) := by
    simpa only [sq] using ht1.mul₀ ht1 hc1 hc1
  have ht11_sq : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => (∏ k ∈ Finset.range N, (1 - q ^ (11 * (k + 1)))) ^ 2)
      (fun q : ℂ => (∏' k : ℕ, (1 - q ^ (11 * (k + 1)))) ^ 2) atTop (Metric.ball (0 : ℂ) r) := by
    simpa only [sq] using ht11.mul₀ ht11 hc11 hc11
  have hq : TendstoLocallyUniformlyOn (fun _ : ℕ => fun q : ℂ => q) (fun q : ℂ => q)
      atTop (Metric.ball (0 : ℂ) r) :=
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε).tendstoLocallyUniformlyOn
  have ht_lhs := hq.mul₀ ht1_sq continuousOn_id (hc1.pow 2)
  have ht_all := ht_lhs.mul₀ ht11_sq (continuousOn_id.mul (hc1.pow 2)) (hc11.pow 2)
  have hEq :
      (((fun (_ : ℕ) (q : ℂ) => q) *
        (fun N q => (∏ k ∈ Finset.range N, (1 - q ^ (k + 1))) ^ 2)) *
        (fun N q => (∏ k ∈ Finset.range N, (1 - q ^ (11 * (k + 1)))) ^ 2)) = F11_partial := by
    funext N q
    exact (F11_partial_eq N q).symm
  have hEqF :
      (((fun q : ℂ => q) * (fun q => (∏' k : ℕ, (1 - q ^ (k + 1))) ^ 2)) *
        (fun q => (∏' k : ℕ, (1 - q ^ (11 * (k + 1)))) ^ 2)) = F11 := rfl
  rwa [hEq, hEqF] at ht_all

theorem F11_differentiableOn : DifferentiableOn ℂ F11 (Metric.ball (0 : ℂ) 1) := by
  intro q hq
  have hqr : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let r : ℝ := (‖q‖ + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hqr_mem : q ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖q‖ < (‖q‖ + 1) / 2
    linarith
  have hDiff : DifferentiableOn ℂ F11 (Metric.ball (0 : ℂ) r) :=
    (F11_tendstoLocallyUniformlyOn hr0 hr1).differentiableOn
      (Eventually.of_forall fun N => by
        rw [show F11_partial N = fun z : ℂ =>
            z * (∏ k ∈ Finset.range N, (1 - z ^ (k + 1))) ^ 2 *
              (∏ k ∈ Finset.range N, (1 - z ^ (11 * (k + 1)))) ^ 2 from
          funext (F11_partial_eq N)]
        fun_prop)
      Metric.isOpen_ball
  exact (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqr_mem)).differentiableWithinAt

private lemma F11_partial_iteratedDeriv_zero (N n : ℕ) :
    iteratedDeriv n (F11_partial N) 0 = (n.factorial : ℂ) * ((poly11 N).coeff n : ℂ) := by
  let Q : Polynomial ℂ := (poly11 N).map (Int.castRingHom ℂ)
  have hEq : F11_partial N = fun q : ℂ =>
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * q ^ k := by
    funext q
    dsimp [F11_partial, Q]
    exact Polynomial.eval_eq_sum_range q
  rw [hEq]
  have hContDiff : ∀ k ∈ Finset.range (Q.natDegree + 1),
      ContDiffAt ℂ n (fun q : ℂ => Q.coeff k * q ^ k) 0 := by
    intro k _
    exact (contDiff_const.mul (contDiff_id.pow k)).contDiffAt
  rw [iteratedDeriv_fun_sum hContDiff]
  have hTerm : ∀ k ∈ Finset.range (Q.natDegree + 1),
      iteratedDeriv n (fun q : ℂ => Q.coeff k * q ^ k) 0 =
        Q.coeff k * (if n = k then (k.factorial : ℂ) else 0) := by
    intro k _
    rw [iteratedDeriv_const_mul_field (Q.coeff k) (fun q : ℂ => q ^ k), iteratedDeriv_fun_pow_zero]
    simp only [apply_ite Nat.cast, Nat.cast_zero]
  rw [Finset.sum_congr rfl hTerm]
  by_cases hn : n < Q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp [Q, Polynomial.coeff_map, mul_comm]
    · intro k _ hkn
      simp [Ne.symm hkn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · have hdeg : Q.natDegree < n := by omega
    have hcoeff0 : (poly11 N).coeff n = 0 := by
      have hQ0 : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      simpa [Q, Polynomial.coeff_map] using hQ0
    rw [Finset.sum_eq_zero]
    · simp [hcoeff0]
    · intro k hk
      have hkn : n ≠ k := by
        have hklt := Finset.mem_range.mp hk
        omega
      simp [hkn]

theorem F11_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n F11 0 = (n.factorial : ℂ) * (c11 n : ℂ) := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hT : ∀ m : ℕ,
      TendstoLocallyUniformlyOn (fun N : ℕ => iteratedDeriv m (F11_partial N))
        (iteratedDeriv m F11) atTop (Metric.ball (0 : ℂ) (1 / 2)) := by
    intro m
    induction m with
    | zero =>
        simpa only [iteratedDeriv_zero] using F11_tendstoLocallyUniformlyOn hr0 hr1
    | succ m ih =>
        have hDiff : ∀ᶠ N in atTop,
            DifferentiableOn ℂ (iteratedDeriv m (F11_partial N)) (Metric.ball (0 : ℂ) (1 / 2)) :=
          Eventually.of_forall fun N => by
            let Q : Polynomial ℂ := (poly11 N).map (Int.castRingHom ℂ)
            have hEq : F11_partial N = fun q : ℂ =>
                ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * q ^ k := by
              funext q
              exact Polynomial.eval_eq_sum_range q
            have hPoly : ContDiff ℂ (↑(m + 1) : WithTop ℕ∞) (F11_partial N) := by
              rw [hEq]
              exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)
            exact (hPoly.differentiable_iteratedDeriv m (by norm_cast; omega)).differentiableOn
        have hd := ih.deriv hDiff Metric.isOpen_ball
        have hL : (deriv ∘ fun N : ℕ => iteratedDeriv m (F11_partial N)) =
            fun N : ℕ => iteratedDeriv (m + 1) (F11_partial N) := by
          funext N x
          exact congrFun (iteratedDeriv_succ (f := F11_partial N) (n := m)).symm x
        have hR : deriv (iteratedDeriv m F11) = iteratedDeriv (m + 1) F11 := by
          funext x
          exact congrFun (iteratedDeriv_succ (f := F11) (n := m)).symm x
        rwa [hL, hR] at hd
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by simp
  have hLim := (hT n).tendsto_at h0_mem
  have hEv : ∀ᶠ N in atTop, iteratedDeriv n (F11_partial N) 0 = (n.factorial : ℂ) * (c11 n : ℂ) := by
    refine Filter.eventually_atTop.mpr ⟨n, fun N hN => ?_⟩
    rw [F11_partial_iteratedDeriv_zero N n, poly11_coeff_eq_c11 hN]
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hEv.mono fun N h => h.symm))

theorem F11_hasSum {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => (c11 n : ℂ) * q ^ n) (F11 q) := by
  have hTaylor := Complex.hasSum_taylorSeries_on_ball F11_differentiableOn hq
  refine hTaylor.congr_fun fun n => ?_
  rw [sub_zero, F11_iteratedDeriv_zero n, smul_eq_mul, smul_eq_mul]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Full level-11 weight-2 cusp form `f₁₁(z) = η(z)² η(11z)²` on `ℍ`. -/
def f11 (z : ℍ) : ℂ :=
  ModularForm.eta (z : ℂ) ^ 2 * ModularForm.eta (11 * (z : ℂ)) ^ 2

theorem f11_eq_F11 (z : ℍ) :
    f11 z = F11 (Function.Periodic.qParam 1 (z : ℂ)) := by
  have hq24 :
      Function.Periodic.qParam 24 (z : ℂ) ^ 2 *
        Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2 =
      Function.Periodic.qParam 1 (z : ℂ) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hq11 :
      Function.Periodic.qParam 1 (11 * (z : ℂ)) =
        Function.Periodic.qParam 1 (z : ℂ) ^ 11 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have heta1 : ∀ n : ℕ,
      ModularForm.eta_q n (z : ℂ) = Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1) := by
    intro n; rfl
  have heta11 : ∀ n : ℕ,
      ModularForm.eta_q n (11 * (z : ℂ)) =
        Function.Periodic.qParam 1 (z : ℂ) ^ (11 * (n + 1)) := by
    intro n
    change Function.Periodic.qParam 1 (11 * (z : ℂ)) ^ (n + 1) = _
    rw [hq11, ← pow_mul]
  dsimp [f11, F11, ModularForm.eta]
  simp_rw [heta1, heta11]
  calc
    (Function.Periodic.qParam 24 (z : ℂ) * ∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))) ^ 2 *
      (Function.Periodic.qParam 24 (11 * (z : ℂ)) * ∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (11 * (n + 1)))) ^ 2
        = (Function.Periodic.qParam 24 (z : ℂ) ^ 2 * Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2) *
          (∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))) ^ 2 *
          (∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (11 * (n + 1)))) ^ 2 := by ring
    _ = Function.Periodic.qParam 1 (z : ℂ) *
          (∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))) ^ 2 *
          (∏' n, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (11 * (n + 1)))) ^ 2 := by rw [hq24]

theorem f11_hasSum (z : ℍ) :
    HasSum (fun n : ℕ => (c11 n : ℂ) * (Function.Periodic.qParam 1 (z : ℂ)) ^ n) (f11 z) := by
  have hmem : Function.Periodic.qParam 1 (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Function.Periodic.norm_qParam, Real.exp_lt_one_iff]
    have him : 0 < z.im := z.im_pos
    rw [UpperHalfPlane.coe_im]
    nlinarith [Real.pi_pos, him]
  simpa only [← f11_eq_F11 z] using F11_hasSum hmem

theorem K11_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (c11 n : ℂ) * Real.exp (-(2 * Real.pi / Real.sqrt 11) * (n : ℝ) * t))
      (K11 t : ℂ) := by
  let z : ℍ := ⟨tau11 t, tau11_mem_upperHalfPlane ht⟩
  have hq : Function.Periodic.qParam 1 (z : ℂ) = Complex.ofReal (q11 t) := by
    unfold Function.Periodic.qParam z tau11 q11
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
  have hS := f11_hasSum z
  rw [hq] at hS
  have hRealIm : HasSum (fun _ : ℕ => (0 : ℝ)) (f11 z).im := by
    have hM := Complex.imCLM.hasSum hS
    refine hM.congr_fun fun n => ?_
    simp [← Complex.ofReal_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  have him0 : (f11 z).im = 0 := hRealIm.unique hasSum_zero
  have hf_eq : f11 z = (K11 t : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him0
  rw [hf_eq] at hS
  refine hS.congr_fun fun n => ?_
  congr 1
  rw [← Complex.ofReal_pow, Complex.ofReal_inj]
  unfold q11
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-! ## Section 3: Full `SL(2, ℤ)` Modular Transformation of `η²⁴` & Global Cusp Bound -/

theorem eta_pow24_S (z : ℍ) :
    ModularForm.eta (ModularGroup.S • z : ℍ) ^ 24 = (z : ℂ) ^ 12 * ModularForm.eta (z : ℂ) ^ 24 := by
  let lhs : ℂ → ℂ := fun w => ModularForm.eta (-w⁻¹) ^ 24
  let rhs : ℂ → ℂ := fun w => w ^ 12 * ModularForm.eta w ^ 24
  have hInvMem : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet, -w⁻¹ ∈ UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    change 0 < w.im at hw
    change 0 < (-w⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr fun h0 => by
      have him0 : w.im = 0 := by rw [h0, Complex.zero_im]
      linarith)
  have hDiffL : DifferentiableOn ℂ lhs UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    change 0 < w.im at hw
    have hw0 : w ≠ 0 := fun h0 => by
      have him0 : w.im = 0 := by rw [h0, Complex.zero_im]
      linarith
    have hEta : DifferentiableAt ℂ ModularForm.eta (-w⁻¹) :=
      ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (hInvMem w hw)
    have hMap : DifferentiableAt ℂ (fun x : ℂ => -x⁻¹) w :=
      (differentiableAt_id.inv hw0).neg
    have hComp : DifferentiableAt ℂ (ModularForm.eta ∘ fun x : ℂ => -x⁻¹) w :=
      hEta.comp w hMap
    exact (hComp.pow 24).differentiableWithinAt
  have hDiffR : DifferentiableOn ℂ rhs UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have hEta : DifferentiableAt ℂ ModularForm.eta w :=
      ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw
    exact (((differentiableAt_id.pow 12).mul (hEta.pow 24))).differentiableWithinAt
  have hAnaL : AnalyticOnNhd ℂ lhs UpperHalfPlane.upperHalfPlaneSet :=
    hDiffL.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hAnaR : AnalyticOnNhd ℂ rhs UpperHalfPlane.upperHalfPlaneSet :=
    hDiffR.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hConv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
    intro x hx y hy a b ha hb _
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hPre : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := hConv.isPreconnected
  have hFreq : ∃ᶠ w in 𝓝[≠] Complex.I, lhs w = rhs w := by
    have hTend : Tendsto (fun y : ℝ => Complex.I * (y : ℂ)) (𝓝[≠] 1) (𝓝[≠] Complex.I) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hCont : Continuous (fun y : ℝ => Complex.I * (y : ℂ)) := by fun_prop
        have hT : Tendsto (fun y : ℝ => Complex.I * (y : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (Complex.I * ((1 : ℝ) : ℂ))) :=
          hCont.continuousAt.tendsto
        simpa using hT.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        intro hEq
        apply hy
        have hIm := congrArg Complex.im hEq
        simpa using hIm
    have hEv : ∀ᶠ y : ℝ in 𝓝[≠] 1, lhs (Complex.I * (y : ℂ)) = rhs (Complex.I * (y : ℂ)) := by
      have hPos : ∀ᶠ y : ℝ in 𝓝[≠] 1, 0 < y :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0))
      filter_upwards [hPos] with y hy
      have hInv := eta_sq_inv_pure_imag hy
      have hInv12 : (ModularForm.eta (Complex.I / (y : ℂ)) ^ 2) ^ 12 =
          ((y : ℂ) * ModularForm.eta (Complex.I * (y : ℂ)) ^ 2) ^ 12 :=
        congrArg (fun u => u ^ 12) hInv
      have hNegInv : -(Complex.I * (y : ℂ))⁻¹ = Complex.I / (y : ℂ) := by
        have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        field_simp [Complex.I_ne_zero, hyC]
        simpa [sq] using Complex.I_mul_I.symm
      have hI12 : (Complex.I * (y : ℂ)) ^ 12 = (y : ℂ) ^ 12 := by
        rw [mul_pow, show (Complex.I : ℂ) ^ 12 = ((Complex.I ^ 2) ^ 6) by ring,
          Complex.I_sq, show (-1 : ℂ) ^ 6 = 1 by norm_num, one_mul]
      dsimp [lhs, rhs]
      rw [hNegInv, hI12]
      calc
        ModularForm.eta (Complex.I / (y : ℂ)) ^ 24
            = (ModularForm.eta (Complex.I / (y : ℂ)) ^ 2) ^ 12 := by ring
        _ = ((y : ℂ) * ModularForm.eta (Complex.I * (y : ℂ)) ^ 2) ^ 12 := hInv12
        _ = (y : ℂ) ^ 12 * ModularForm.eta (Complex.I * (y : ℂ)) ^ 24 := by ring
    exact hTend.frequently hEv.frequently
  have hI_mem : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
  have hEqOn := hAnaL.eqOn_of_preconnected_of_frequently_eq hAnaR hPre hI_mem hFreq
  have hz := hEqOn z.2
  dsimp [lhs, rhs] at hz
  rw [UpperHalfPlane.modular_S_smul]
  simpa using hz

theorem eta_pow24_T (z : ℍ) :
    ModularForm.eta (ModularGroup.T • z : ℍ) ^ 24 = ModularForm.eta (z : ℂ) ^ 24 := by
  rw [UpperHalfPlane.modular_T_smul]
  have hcoe : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + (z : ℂ) := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [hcoe]
  have hq24 : Function.Periodic.qParam 24 (1 + (z : ℂ)) ^ 24 =
      Function.Periodic.qParam 24 (z : ℂ) ^ 24 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 :
        ((24 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (1 + (z : ℂ)) / ((24 : ℝ) : ℂ)) =
          ((24 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (z : ℂ) / ((24 : ℝ) : ℂ)) +
            2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have heta_q : ∀ n : ℕ, ModularForm.eta_q n (1 + (z : ℂ)) = ModularForm.eta_q n (z : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h1 :
        2 * ↑Real.pi * Complex.I * (↑n + 1) * (1 + (z : ℂ)) =
          2 * ↑Real.pi * Complex.I * (↑n + 1) * (z : ℂ) +
            ((n + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  unfold ModularForm.eta
  simp_rw [heta_q, mul_pow]
  rw [hq24]

def slDenom (g : SL(2, ℤ)) (z : ℍ) : ℂ :=
  UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z

private lemma slDenom_one (z : ℍ) : slDenom 1 z = 1 := by
  dsimp [slDenom]
  have h1 : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 := by simp [ModularGroup.coe]
  rw [h1, UpperHalfPlane.denom_one]

private lemma slDenom_S (z : ℍ) : slDenom ModularGroup.S z = (z : ℂ) :=
  ModularGroup.denom_S z

private lemma slDenom_T (z : ℍ) : slDenom ModularGroup.T z = 1 := by
  dsimp [slDenom]
  simp [ModularGroup.denom_apply, ModularGroup.T]

private lemma slDenom_mul (g h : SL(2, ℤ)) (z : ℍ) :
    slDenom (g * h) z = slDenom g (h • z) * slDenom h z := by
  dsimp [slDenom]
  have hmul : ((g * h : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) * (h : GL (Fin 2) ℝ) := by
    simp [ModularGroup.coe]
  rw [hmul]
  have h1 := UpperHalfPlane.denom_cocycle' (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z
  have hdet : (0 : ℝ) < (h : GL (Fin 2) ℝ).det.val := by
    simp [ModularGroup.det_coe]
  simpa [UpperHalfPlane.σ, hdet, ModularGroup.sl_moeb] using h1

theorem eta_pow24_sl_action (γ : SL(2, ℤ)) :
    ∀ z : ℍ,
      ModularForm.eta (γ • z : ℍ) ^ 24 =
        (slDenom γ z) ^ 12 * ModularForm.eta (z : ℂ) ^ 24 := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | mem g hg =>
      rcases hg with rfl | rfl
      · intro z
        rw [slDenom_S]
        exact eta_pow24_S z
      · intro z
        rw [slDenom_T, one_pow, one_mul]
        exact eta_pow24_T z
  | one =>
      intro z
      rw [slDenom_one, one_pow, one_mul, one_smul]
  | mul g h _ _ ihg ihh =>
      intro z
      rw [mul_smul, ihg (h • z), ihh z, slDenom_mul, mul_pow]
      ring
  | inv g _ ihg =>
      intro z
      have hcoc := slDenom_mul g g⁻¹ z
      rw [mul_inv_cancel, slDenom_one] at hcoc
      have hinv : slDenom g (g⁻¹ • z) * slDenom g⁻¹ z = 1 := hcoc.symm
      have hrec := ihg (g⁻¹ • z)
      rw [smul_inv_smul] at hrec
      calc
        ModularForm.eta (g⁻¹ • z : ℍ) ^ 24
            = (slDenom g (g⁻¹ • z) * slDenom g⁻¹ z) ^ 12 *
                ModularForm.eta (g⁻¹ • z : ℍ) ^ 24 := by rw [hinv, one_pow, one_mul]
        _ = (slDenom g⁻¹ z) ^ 12 *
              ((slDenom g (g⁻¹ • z)) ^ 12 * ModularForm.eta (g⁻¹ • z : ℍ) ^ 24) := by ring
        _ = (slDenom g⁻¹ z) ^ 12 * ModularForm.eta (z : ℂ) ^ 24 := by rw [← hrec]

theorem eta_im_pow_norm_bound :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ z : ℍ, z.im ^ 6 * ‖ModularForm.eta (z : ℂ)‖ ^ 24 ≤ M₁ := by
  let C_prod : ℝ := Real.exp (∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1)))
  have hSumm_pi : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1))) := by
    have hEq : (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1))) =
        fun n : ℕ => Real.exp (-Real.pi) * (Real.exp (-Real.pi)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hEq]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
  let C_q : ℝ := (6 : ℕ).factorial / (2 * Real.pi) ^ 6
  let M₁ : ℝ := C_q * C_prod ^ 24
  have hM₁_pos : 0 < M₁ := by
    dsimp [M₁, C_q, C_prod]
    positivity
  refine ⟨M₁, hM₁_pos, fun z => ?_⟩
  obtain ⟨γ, hγ_im, _⟩ := ModularGroup.exists_one_half_le_im_smul_and_norm_denom_le z
  let τ : ℍ := γ • z
  have hτ_im_ge : 1 / 2 ≤ τ.im := hγ_im
  have him_inv : τ.im ^ 6 * ‖ModularForm.eta (τ : ℂ)‖ ^ 24 =
      z.im ^ 6 * ‖ModularForm.eta (z : ℂ)‖ ^ 24 := by
    have hact := eta_pow24_sl_action γ z
    have hnorm := congrArg (norm : ℂ → ℝ) hact
    rw [norm_pow, norm_mul, norm_pow, norm_pow] at hnorm
    have him := ModularGroup.im_smul_eq_div_normSq γ z
    have hnsq : Complex.normSq (slDenom γ z) = ‖slDenom γ z‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    have hden_ne : ‖slDenom γ z‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
    have him' : τ.im = z.im / Complex.normSq (slDenom γ z) := him
    rw [him', hnsq, div_pow, ← pow_mul]
    change (z.im ^ 6 / ‖slDenom γ z‖ ^ 12) * ‖ModularForm.eta (γ • z : ℍ)‖ ^ 24 =
      z.im ^ 6 * ‖ModularForm.eta (z : ℂ)‖ ^ 24
    rw [hnorm]
    field_simp [hden_ne]
  rw [← him_inv]
  have hq24 : ‖Function.Periodic.qParam 24 (τ : ℂ)‖ ^ 24 = Real.exp (-2 * Real.pi * τ.im) := by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, ← Real.exp_nat_mul]
    congr 1; ring
  have hτ_q_le : τ.im ^ 6 * ‖Function.Periodic.qParam 24 (τ : ℂ)‖ ^ 24 ≤ C_q := by
    rw [hq24]
    have h2pi_pos : 0 < 2 * Real.pi * τ.im := by positivity [τ.im_pos, Real.pi_pos]
    have hfac := Real.pow_div_factorial_le_exp (2 * Real.pi * τ.im) h2pi_pos.le 6
    have hexp_le : Real.exp (-2 * Real.pi * τ.im) ≤ ((6 : ℕ).factorial : ℝ) / (2 * Real.pi * τ.im) ^ 6 := by
      rw [show -2 * Real.pi * τ.im = -(2 * Real.pi * τ.im) by ring, Real.exp_neg]
      have hpos : 0 < (2 * Real.pi * τ.im) ^ 6 / ((6 : ℕ).factorial : ℝ) := by positivity
      simpa [inv_div] using (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hfac
    calc
      τ.im ^ 6 * Real.exp (-2 * Real.pi * τ.im)
          ≤ τ.im ^ 6 * (((6 : ℕ).factorial : ℝ) / (2 * Real.pi * τ.im) ^ 6) :=
            mul_le_mul_of_nonneg_left hexp_le (pow_nonneg τ.im_pos.le 6)
      _ = C_q := by
            dsimp [C_q]
            have hτ_ne : τ.im ≠ 0 := τ.im_pos.ne'
            field_simp [hτ_ne, Real.pi_ne_zero]
  have htprod_le : ‖∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))‖ ≤ C_prod := by
    have hSumm_τ : Summable (fun n : ℕ => ‖-ModularForm.eta_q n (τ : ℂ)‖) :=
      ModularForm.summable_eta_q τ
    have hm : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (τ : ℂ)) := by
      simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hSumm_τ
    have hTend : Tendsto (fun N : ℕ => ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n (τ : ℂ))‖)
        atTop (nhds ‖∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ))‖) :=
      continuous_norm.continuousAt.tendsto.comp hm.hasProd.tendsto_prod_nat
    refine le_of_tendsto hTend (Eventually.of_forall fun N => ?_)
    have hTerm : ∀ n : ℕ, ‖1 - ModularForm.eta_q n (τ : ℂ)‖ ≤
        Real.exp (Real.exp (-Real.pi * ((n : ℝ) + 1))) := by
      intro n
      have hnorm : ‖ModularForm.eta_q n (τ : ℂ)‖ ≤ Real.exp (-Real.pi * ((n : ℝ) + 1)) := by
        rw [ModularForm.eta_q_eq_cexp]
        have hArg : 2 * ↑Real.pi * Complex.I * (↑n + 1) * (τ : ℂ) =
            Complex.I * Complex.ofReal (2 * Real.pi * ((n : ℝ) + 1)) * (τ : ℂ) := by
          push_cast; ring
        have hRe : (2 * ↑Real.pi * Complex.I * (↑n + 1) * (τ : ℂ)).re =
            -2 * Real.pi * ((n : ℝ) + 1) * τ.im := by
          rw [hArg, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im]
          ring
        rw [Complex.norm_exp, hRe]
        apply Real.exp_le_exp.mpr
        calc
          -2 * Real.pi * ((n : ℝ) + 1) * τ.im
              = -(2 * τ.im) * (Real.pi * ((n : ℝ) + 1)) := by ring
          _ ≤ -1 * (Real.pi * ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith [hτ_im_ge]) (by positivity)
          _ = -Real.pi * ((n : ℝ) + 1) := by ring
      have htri : ‖1 - ModularForm.eta_q n (τ : ℂ)‖ ≤ 1 + ‖ModularForm.eta_q n (τ : ℂ)‖ := by
        simpa [norm_one] using norm_sub_le (1 : ℂ) (ModularForm.eta_q n (τ : ℂ))
      have hexp1 : 1 + Real.exp (-Real.pi * ((n : ℝ) + 1)) ≤
          Real.exp (Real.exp (-Real.pi * ((n : ℝ) + 1))) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.exp (-Real.pi * ((n : ℝ) + 1)))
      linarith
    calc
      ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n (τ : ℂ))‖
          = ∏ n ∈ Finset.range N, ‖1 - ModularForm.eta_q n (τ : ℂ)‖ := norm_prod _ _
      _ ≤ ∏ n ∈ Finset.range N, Real.exp (Real.exp (-Real.pi * ((n : ℝ) + 1))) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun n _ => hTerm n)
      _ = Real.exp (∑ n ∈ Finset.range N, Real.exp (-Real.pi * ((n : ℝ) + 1))) := by
            rw [Real.exp_sum]
      _ ≤ C_prod := Real.exp_le_exp.mpr
            (hSumm_pi.sum_le_tsum (Finset.range N) (fun n _ => (Real.exp_pos _).le))
  have heta_norm : ‖ModularForm.eta (τ : ℂ)‖ ^ 24 ≤
      ‖Function.Periodic.qParam 24 (τ : ℂ)‖ ^ 24 * C_prod ^ 24 := by
    unfold ModularForm.eta
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htprod_le 24) (by positivity)
  calc
    τ.im ^ 6 * ‖ModularForm.eta (τ : ℂ)‖ ^ 24
        ≤ τ.im ^ 6 * (‖Function.Periodic.qParam 24 (τ : ℂ)‖ ^ 24 * C_prod ^ 24) :=
          mul_le_mul_of_nonneg_left heta_norm (pow_nonneg τ.im_pos.le 6)
    _ = (τ.im ^ 6 * ‖Function.Periodic.qParam 24 (τ : ℂ)‖ ^ 24) * C_prod ^ 24 := by ring
    _ ≤ C_q * C_prod ^ 24 := mul_le_mul_of_nonneg_right hτ_q_le (by positivity)

theorem f11_im_mul_norm_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℍ, z.im * ‖f11 z‖ ≤ M := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := eta_im_pow_norm_bound
  let M : ℝ := (M₁ ^ 2 / 11 ^ 6) ^ ((1 / 12 : ℝ))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM_pos, fun z => ?_⟩
  let z11 : ℍ := ⟨11 * (z : ℂ), by
    change 0 < (11 * (z : ℂ)).im
    simp [Complex.mul_im, z.im_pos]⟩
  have h1 := hM₁ z
  have h11 := hM₁ z11
  have hz11_im : z11.im = 11 * z.im := by
    change (11 * (z : ℂ)).im = 11 * z.im
    simp [Complex.mul_im]
  have hf11_norm : ‖f11 z‖ = ‖ModularForm.eta (z : ℂ)‖ ^ 2 * ‖ModularForm.eta (z11 : ℂ)‖ ^ 2 := by
    dsimp [f11, z11]
    rw [norm_mul, norm_pow, norm_pow]
  have hpow12 : (z.im * ‖f11 z‖) ^ 12 ≤ M₁ ^ 2 / 11 ^ 6 := by
    rw [hf11_norm]
    have hlhs : (z.im * (‖ModularForm.eta (z : ℂ)‖ ^ 2 * ‖ModularForm.eta (z11 : ℂ)‖ ^ 2)) ^ 12 =
        (z.im ^ 6 * ‖ModularForm.eta (z : ℂ)‖ ^ 24) *
          (z11.im ^ 6 * ‖ModularForm.eta (z11 : ℂ)‖ ^ 24) / 11 ^ 6 := by
      rw [hz11_im]
      ring
    rw [hlhs]
    calc
      (z.im ^ 6 * ‖ModularForm.eta (z : ℂ)‖ ^ 24) *
          (z11.im ^ 6 * ‖ModularForm.eta (z11 : ℂ)‖ ^ 24) / 11 ^ 6
          ≤ (M₁ * M₁) / 11 ^ 6 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul h1 h11 (by positivity) hM₁_pos.le) (by positivity)
      _ = M₁ ^ 2 / 11 ^ 6 := by ring
  have hM12 : M ^ (12 : ℕ) = M₁ ^ 2 / 11 ^ 6 := by
    dsimp [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← hM12] at hpow12
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow12

/-! ## Section 4: Parseval `O(n^(3/2))` Bound & `K11_L11_eq_LSeries` -/

private lemma c11_summable_norm_exp {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => ‖(c11 n : ℂ)‖ * Real.exp (-2 * Real.pi * (n : ℝ) * y)) := by
  let r : ℝ := Real.exp (-2 * Real.pi * y)
  let r' : ℝ := Real.exp (-Real.pi * y)
  have hr'_pos : 0 < r' := Real.exp_pos _
  have hr'_lt1 : r' < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hy])
  have hmem : (r' : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos]
    exact hr'_lt1
  have hSum' := (F11_hasSum hmem).summable
  have hTend : Tendsto (fun n : ℕ => ‖(c11 n : ℂ) * (r' : ℂ) ^ n‖) atTop (nhds 0) := by
    simpa using hSum'.tendsto_atTop_zero.norm
  obtain ⟨B, hB⟩ := hTend.bddAbove_range
  have hr_eq : ∀ n : ℕ, Real.exp (-2 * Real.pi * (n : ℝ) * y) = r ^ n := fun n => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hr_div_lt : r / r' < 1 := by
    rw [div_lt_one hr'_pos]
    dsimp [r, r']
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hy])
  have hGeom : Summable (fun n : ℕ => B * (r / r') ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hr_div_lt).mul_left B
  refine hGeom.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  have hBn : ‖(c11 n : ℂ)‖ * r' ^ n ≤ B := by
    have := hB ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'_pos] using this
  rw [hr_eq n, div_pow]
  have hr'n_pos : 0 < r' ^ n := pow_pos hr'_pos n
  calc
    ‖(c11 n : ℂ)‖ * r ^ n
        = (‖(c11 n : ℂ)‖ * r' ^ n) * (r ^ n / r' ^ n) := by field_simp [hr'n_pos.ne']
    _ ≤ B * (r ^ n / r' ^ n) := mul_le_mul_of_nonneg_right hBn (by positivity)

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    let c : ℂ := 2 * ↑Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hInt := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hInt
    have hExp1 : Complex.exp c = 1 := by
      dsimp [c]
      rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hExp1, sub_self, zero_div] at hInt
    exact hInt

private lemma fourier_term_eq (x y : ℝ) (n : ℕ) :
    (c11 n : ℂ) * (Function.Periodic.qParam 1 ((x : ℂ) + Complex.I * (y : ℂ))) ^ n =
      (c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  unfold Function.Periodic.qParam
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc (c11 n : ℂ), ← Complex.exp_add]
  congr 1
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hArg :
      (n : ℂ) * (2 * ↑Real.pi * Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)) / ((1 : ℝ) : ℂ)) =
        2 * ↑Real.pi * (Complex.I * Complex.I) * (n : ℂ) * (y : ℂ) +
          2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ) := by
    simp only [Complex.ofReal_one, div_one]; ring
  rw [hArg, hI]
  push_cast; ring

private lemma star_fourier_term (x y : ℝ) (n : ℕ) :
    star ((c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
      (c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  simp only [star_mul', Complex.star_def, map_intCast, Complex.conj_ofReal, ← Complex.exp_conj]
  have hArg :
      (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) =
        -2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hArg]

private lemma parseval_diagonal_sum_eq {y : ℝ} (hy : 0 < y)
    (hSumm : Summable (fun n : ℕ => (c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y))) :
    (∑' p : ℕ × ℕ,
      if p.1 = p.2 then ((c11 p.1 : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (p.1 : ℝ) * y))
      else 0) =
      ∑' n : ℕ, ((c11 n : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (n : ℝ) * y)) := by
  let f : ℕ → ℂ := fun n =>
    ((c11 n : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (n : ℝ) * y))
  have hSummC : Summable f := by
    have h1 := (Complex.ofRealCLM.hasSum hSumm.hasSum).summable
    refine h1.congr fun n => ?_
    dsimp [f]
    simp [Complex.ofRealCLM_apply]
  have hSummNorm : Summable (fun p : ℕ × ℕ =>
      (‖(c11 p.1 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.1 : ℝ) * y)) *
        (‖(c11 p.2 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.2 : ℝ) * y))) :=
    Summable.mul_of_nonneg (c11_summable_norm_exp hy) (c11_summable_norm_exp hy)
      (fun _ => by positivity) (fun _ => by positivity)
  have hSumm2 : Summable (fun p : ℕ × ℕ => if p.1 = p.2 then f p.1 else 0) := by
    refine hSummNorm.of_norm_bounded fun p => ?_
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, ← hp]
      dsimp [f]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show -4 * Real.pi * (p.1 : ℝ) * y = (-2 * Real.pi * (p.1 : ℝ) * y) + (-2 * Real.pi * (p.1 : ℝ) * y) by ring,
        Real.exp_add]
      ring_nf; rfl
    · rw [if_neg hp, norm_zero]
      positivity
  rw [hSumm2.tsum_prod]
  refine tsum_congr fun m => ?_
  simp only [eq_comm (a := m), tsum_ite_eq]
  rfl

private def shiftIm (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ :=
  ⟨(x : ℂ) + Complex.I * (y : ℂ), by
    change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im
    simp [hy]⟩

private lemma shiftIm_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (shiftIm y hy x).im = y := by
  change ((x : ℂ) + Complex.I * (y : ℂ)).im = y
  simp

private lemma f11_shiftIm_continuous {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => f11 (shiftIm y hy x)) := by
  have hEta : Continuous (fun x : ℝ => ModularForm.eta ((x : ℂ) + Complex.I * (y : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet ?_).continuousAt.comp
      (by fun_prop)
    change 0 < ((x : ℂ) + Complex.I * (y : ℂ)).im
    simp [hy]
  have hEta11 : Continuous (fun x : ℝ => ModularForm.eta (11 * ((x : ℂ) + Complex.I * (y : ℂ)))) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet ?_).continuousAt.comp
      (by fun_prop)
    change 0 < (11 * ((x : ℂ) + Complex.I * (y : ℂ))).im
    simp [Complex.mul_im, hy]
  change Continuous (fun x : ℝ =>
    ModularForm.eta ((x : ℂ) + Complex.I * (y : ℂ)) ^ 2 *
      ModularForm.eta (11 * ((x : ℂ) + Complex.I * (y : ℂ))) ^ 2)
  exact (hEta.pow 2).mul (hEta11.pow 2)

private lemma c11_summable_sq_exp {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => (c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y)) := by
  have hNormSum := c11_summable_norm_exp hy
  have hSummNorm2D : Summable (fun p : ℕ × ℕ =>
      (‖(c11 p.1 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.1 : ℝ) * y)) *
        (‖(c11 p.2 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.2 : ℝ) * y))) :=
    Summable.mul_of_nonneg hNormSum hNormSum (fun _ => by positivity) (fun _ => by positivity)
  have hDiag := hSummNorm2D.comp_injective (i := fun n : ℕ => (n, n)) (fun _ _ h => (Prod.mk.inj h).1)
  refine hDiag.congr fun n => ?_
  dsimp [Function.comp_def]
  rw [Complex.norm_intCast,
    show -4 * Real.pi * (n : ℝ) * y = (-2 * Real.pi * (n : ℝ) * y) + (-2 * Real.pi * (n : ℝ) * y) by ring,
    Real.exp_add, ← sq_abs (c11 n : ℝ)]
  ring

private lemma exp_two_pi_I_norm (m : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hArg : 2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
      Complex.I * Complex.ofReal (2 * Real.pi * (m : ℝ) * x) := by
    push_cast; ring
  have hRe : (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ)).re = 0 := by
    rw [hArg, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp
  rw [hRe, Real.exp_zero]

private lemma c11_parseval_integral_eq {y : ℝ} (hy : 0 < y) :
    (∑' n : ℕ, (c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y)) =
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖f11 (shiftIm y hy x)‖ ^ 2 := by
  have hNormSum := c11_summable_norm_exp hy
  let g : ℝ → ℂ := fun x => f11 (shiftIm y hy x)
  have hg_sum : ∀ x : ℝ,
      HasSum (fun n : ℕ =>
        (c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) (g x) := by
    intro x
    refine (f11_hasSum (shiftIm y hy x)).congr_fun fun n => ?_
    exact (fourier_term_eq x y n).symm
  let term2D : ℕ × ℕ → ℝ → ℂ := fun p x =>
    (c11 p.1 : ℂ) * (c11 p.2 : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * ((p.1 : ℝ) + (p.2 : ℝ)) * y)) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * (x : ℂ))
  have hNorm2D : ∀ (p : ℕ × ℕ) (x : ℝ),
      ‖term2D p x‖ =
        (‖(c11 p.1 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.1 : ℝ) * y)) *
          (‖(c11 p.2 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.2 : ℝ) * y)) := by
    intro p x
    dsimp [term2D]
    have hExp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * (x : ℂ))‖ = 1 := by
      simpa [Int.cast_sub, Int.cast_natCast] using exp_two_pi_I_norm ((p.1 : ℤ) - (p.2 : ℤ)) x
    rw [norm_mul, hExp1, mul_one, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show -2 * Real.pi * ((p.1 : ℝ) + (p.2 : ℝ)) * y =
        (-2 * Real.pi * (p.1 : ℝ) * y) + (-2 * Real.pi * (p.2 : ℝ) * y) by ring,
      Real.exp_add]
    ring
  have hSummNorm2D : Summable (fun p : ℕ × ℕ =>
      (‖(c11 p.1 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.1 : ℝ) * y)) *
        (‖(c11 p.2 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.2 : ℝ) * y))) :=
    Summable.mul_of_nonneg hNormSum hNormSum (fun _ => by positivity) (fun _ => by positivity)
  have hProdEq : ∀ x : ℝ, ((‖g x‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, term2D p x := by
    intro x
    have h1 : g x * star (g x) =
        (∑' m : ℕ, (c11 m : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (m : ℝ) * y)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
        (∑' n : ℕ, (c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by
      rw [(hg_sum x).tsum_eq]
      congr 1
      rw [← (hg_sum x).star.tsum_eq]
      exact tsum_congr fun n => star_fourier_term x y n
    have h2 : g x * star (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [← h2, h1]
    have hSumm1 : Summable (fun m : ℕ =>
        ‖(c11 m : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (m : ℝ) * y)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))‖) := by
      refine hNormSum.congr fun m => ?_
      have hEm : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
        simpa using exp_two_pi_I_norm (m : ℤ) x
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        hEm, mul_one]
    have hSumm2 : Summable (fun n : ℕ =>
        ‖(c11 n : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * y)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖) := by
      refine hNormSum.congr fun n => ?_
      have hNegExp : ‖Complex.exp (-2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
        simpa [neg_mul, mul_neg] using exp_two_pi_I_norm (-(n : ℤ)) x
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        hNegExp, mul_one]
    rw [tsum_mul_tsum_of_summable_norm hSumm1 hSumm2]
    refine tsum_congr fun p => ?_
    dsimp [term2D]
    rw [show (c11 p.1 : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * ↑p.1 * y)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑x) *
        ((c11 p.2 : ℂ) * Complex.ofReal (Real.exp (-2 * Real.pi * ↑p.2 * y)) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑p.2 * ↑x)) =
        (c11 p.1 : ℂ) * (c11 p.2 : ℂ) *
          (Complex.ofReal (Real.exp (-2 * Real.pi * ↑p.1 * y)) *
            Complex.ofReal (Real.exp (-2 * Real.pi * ↑p.2 * y))) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 * ↑x) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑p.2 * ↑x)) by ring]
    rw [← Complex.ofReal_mul, ← Real.exp_add, ← Complex.exp_add]
    congr 2
    · congr 1; ring
    · push_cast; ring
  have hIntTerm : ∀ p : ℕ × ℕ,
      Integrable (fun x : ℝ => term2D p x) (volume.restrict (Set.Ioc 0 1)) :=
    fun p => Continuous.integrableOn_Ioc (by fun_prop)
  have hIntNorm : Summable (fun p : ℕ × ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖term2D p x‖) := by
    refine hSummNorm2D.congr fun p => ?_
    have hEq : Set.EqOn (fun x : ℝ => ‖term2D p x‖)
        (fun _ : ℝ => (‖(c11 p.1 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.1 : ℝ) * y)) *
          (‖(c11 p.2 : ℂ)‖ * Real.exp (-2 * Real.pi * (p.2 : ℝ) * y))) (Set.Ioc 0 1) :=
      fun x _ => hNorm2D p x
    rw [setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_const]
    simp
  have hSwap := integral_tsum_of_summable_integral_norm hIntTerm hIntNorm
  have hInt2D : ∀ p : ℕ × ℕ,
      (∫ x in Set.Ioc (0 : ℝ) 1, term2D p x) =
        if p.1 = p.2 then ((c11 p.1 : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (p.1 : ℝ) * y))
        else 0 := by
    intro p
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp [term2D]
    rw [intervalIntegral.integral_const_mul]
    have hExpInt := integral_exp_two_pi_I_int ((p.1 : ℤ) - (p.2 : ℤ))
    push_cast at hExpInt ⊢
    rw [hExpInt]
    by_cases hp : p.1 = p.2
    · have hsub : (p.1 : ℤ) - (p.2 : ℤ) = 0 := by omega
      rw [if_pos hsub, if_pos hp, mul_one, hp]
      push_cast
      rw [← sq]
      congr 1
      congr 1
      ring
    · have hsub : (p.1 : ℤ) - (p.2 : ℤ) ≠ 0 := by omega
      rw [if_neg hsub, if_neg hp, mul_zero]
  have hSummR := c11_summable_sq_exp hy
  have hDiag := parseval_diagonal_sum_eq hy hSummR
  have hIntEq :
      (∑' n : ℕ, ((c11 n : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (n : ℝ) * y))) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hDiag]
    simp_rw [← hInt2D]
    rw [hSwap]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => (hProdEq x).symm
  have hIntR : Integrable (fun x : ℝ => ‖g x‖ ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
    ((f11_shiftIm_continuous hy).norm.pow 2).integrableOn_Ioc
  have hC := congrArg Complex.re hIntEq
  have hLHS_re : (∑' n : ℕ, ((c11 n : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (n : ℝ) * y))).re =
      ∑' n : ℕ, (c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y) := by
    have hMap := Complex.ofRealCLM.map_tsum hSummR
    have hEqF : (fun n : ℕ => ((c11 n : ℂ) ^ 2) * Complex.ofReal (Real.exp (-4 * Real.pi * (n : ℝ) * y))) =
        fun n : ℕ => Complex.ofRealCLM ((c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y)) := by
      funext n; simp [Complex.ofRealCLM_apply]
    rw [hEqF, ← hMap]
    simp
  have hRHS_re : (∫ x in Set.Ioc (0 : ℝ) 1, ((‖g x‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 := by
    have hMap := Complex.ofRealCLM.integral_comp_comm hIntR
    have hEqF : (fun x : ℝ => ((‖g x‖ ^ 2 : ℝ) : ℂ)) = fun x : ℝ => Complex.ofRealCLM (‖g x‖ ^ 2) := rfl
    rw [hEqF, hMap]
    simp
  linarith [hC, hLHS_re, hRHS_re]

theorem c11_parseval_sq_sum_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2 ≤ C₂ * (N : ℝ) ^ 2 := by
  obtain ⟨M, hM_pos, hM⟩ := f11_im_mul_norm_bound
  let C₂ : ℝ := Real.exp (4 * Real.pi) * M ^ 2
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨C₂, hC₂_pos, fun N hN => ?_⟩
  let y : ℝ := 1 / (N : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hPars := c11_parseval_integral_eq hy
  have hIntBound :
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖f11 (shiftIm y hy x)‖ ^ 2 ≤ M ^ 2 * (N : ℝ) ^ 2 := by
    have hg_le : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖f11 (shiftIm y hy x)‖ ^ 2 ≤ M ^ 2 * (N : ℝ) ^ 2 := by
      intro x _
      have hMz := hM (shiftIm y hy x)
      rw [shiftIm_im hy x] at hMz
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnorm : ‖f11 (shiftIm y hy x)‖ ≤ M * (N : ℝ) := by
        dsimp [y] at hMz
        calc
          ‖f11 (shiftIm y hy x)‖ = ((1 / (N : ℝ)) * ‖f11 (shiftIm y hy x)‖) * (N : ℝ) := by
            field_simp [hN_pos.ne']
          _ ≤ M * (N : ℝ) := mul_le_mul_of_nonneg_right hMz hN_pos.le
      calc
        ‖f11 (shiftIm y hy x)‖ ^ 2 ≤ (M * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = M ^ 2 * (N : ℝ) ^ 2 := by ring
    have hIntR : Integrable (fun x : ℝ => ‖f11 (shiftIm y hy x)‖ ^ 2) (volume.restrict (Set.Ioc 0 1)) :=
      ((f11_shiftIm_continuous hy).norm.pow 2).integrableOn_Ioc
    calc
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖f11 (shiftIm y hy x)‖ ^ 2
          ≤ ∫ _x in Set.Ioc (0 : ℝ) 1, (M ^ 2 * (N : ℝ) ^ 2) :=
            setIntegral_mono_on hIntR (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc hg_le
      _ = M ^ 2 * (N : ℝ) ^ 2 := by rw [setIntegral_const]; simp
  have hSummR := c11_summable_sq_exp hy
  have hSubSum :
      ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) * y) ≤
        M ^ 2 * (N : ℝ) ^ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) * y)
          ≤ ∑' n : ℕ, (c11 n : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (n : ℝ) * y) :=
            hSummR.sum_le_tsum (Finset.Icc 1 N) (fun n _ => by positivity)
      _ = ∫ x in Set.Ioc (0 : ℝ) 1, ‖f11 (shiftIm y hy x)‖ ^ 2 := hPars
      _ ≤ M ^ 2 * (N : ℝ) ^ 2 := hIntBound
  have hTermMin :
      Real.exp (-4 * Real.pi) * ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hky : (k : ℝ) * y ≤ 1 := by
      dsimp [y]
      calc (k : ℝ) * (1 / (N : ℝ)) = (k : ℝ) / (N : ℝ) := by ring
        _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hk_le hN_pos.le
        _ = 1 := div_self hN_pos.ne'
    have hexp : Real.exp (-4 * Real.pi) ≤ Real.exp (-4 * Real.pi * (k : ℝ) * y) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, hky]
    calc
      Real.exp (-4 * Real.pi) * (c11 k : ℝ) ^ 2
          = (c11 k : ℝ) ^ 2 * Real.exp (-4 * Real.pi) := by ring
      _ ≤ (c11 k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) * y) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
  have hMul := le_trans hTermMin hSubSum
  have hexp_pos : 0 < Real.exp (-4 * Real.pi) := Real.exp_pos _
  calc
    ∑ k ∈ Finset.Icc 1 N, (c11 k : ℝ) ^ 2
        ≤ (Real.exp (-4 * Real.pi))⁻¹ * (M ^ 2 * (N : ℝ) ^ 2) := by
          rw [inv_mul_eq_div, le_div_iff₀ hexp_pos]
          linarith
    _ = C₂ * (N : ℝ) ^ 2 := by
          dsimp [C₂]
          rw [← Real.exp_neg, show -(-4 * Real.pi) = 4 * Real.pi by ring]
          ring

theorem c11_partial_sum_bigO :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((3 / 2 : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hParseval⟩ := c11_parseval_sq_sum_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt C₂, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 n)
    (fun _ : ℕ => (1 : ℝ)) (fun k : ℕ => ‖(c11 k : ℂ)‖)
  have hCard : (Finset.Icc 1 n).card = n := by simp
  have hSum1 : ∑ _ ∈ Finset.Icc 1 n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp [hCard]
  have hSum2 : ∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖ ^ 2 = ∑ k ∈ Finset.Icc 1 n, (c11 k : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.norm_intCast, sq_abs]
  rw [hSum1, hSum2] at hCS
  have hSq : (∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖) ^ 2 ≤ C₂ * (n : ℝ) ^ 3 := by
    calc
      (∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖) ^ 2
          ≤ (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (c11 k : ℝ) ^ 2 := by
            simpa only [one_mul] using hCS
      _ ≤ (n : ℝ) * (C₂ * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hParseval n hn) (Nat.cast_nonneg n)
      _ = C₂ * (n : ℝ) ^ 3 := by ring
  have hLHS_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRHS_nonneg : 0 ≤ Real.sqrt C₂ * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hPow : (Real.sqrt C₂ * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = C₂ * (n : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hC₂_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hLe : ∑ k ∈ Finset.Icc 1 n, ‖(c11 k : ℂ)‖ ≤ Real.sqrt C₂ * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← sq_le_sq₀ hLHS_nonneg hRHS_nonneg, hPow]
    exact hSq
  rw [Real.norm_of_nonneg hLHS_nonneg, Real.norm_of_nonneg (by positivity)]
  exact hLe

theorem c11_LSeriesSummable {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable (fun n : ℕ => (c11 n : ℂ)) s :=
  LSeriesSummable_of_sum_norm_bigO c11_partial_sum_bigO (by norm_num) hs

/-- Unconditional Mellin = `LSeries` identity for `K₁₁` across the entire half-plane
`Re(s) > 3 / 2`: `K11_L11 s = LSeries (fun n => (c11 n : ℂ)) s`. -/
theorem K11_L11_eq_LSeries {s : ℂ} (hs : (3 / 2 : ℝ) < s.re) :
    ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
        K11_lambda11 s =
      LSeries (fun n : ℕ => (c11 n : ℂ)) s := by
  let α : ℝ := 2 * Real.pi / Real.sqrt 11
  have hα_pos : 0 < α := by positivity
  have hs_pos : 0 < s.re := by linarith
  have hp : ∀ n : ℕ, (c11 n : ℂ) = 0 ∨ 0 < α * (n : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · left; simp [c11_zero]
    · right; exact mul_pos hα_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (c11 n : ℂ) * Real.exp (-(α * (n : ℝ)) * t)) (K11 t : ℂ) := by
    intro t ht
    simpa [α, neg_mul, mul_assoc] using K11_hasSum ht
  have hLS : LSeriesSummable (fun n : ℕ => (c11 n : ℂ)) s := c11_LSeriesSummable hs
  have hTermSum : Summable (fun n : ℕ => ‖(c11 n : ℂ)‖ / (α * (n : ℝ)) ^ s.re) := by
    have hNorm : Summable (fun n : ℕ => ‖LSeries.term (fun k => (c11 k : ℂ)) s n‖) :=
      hLS.norm
    have hScaled := hNorm.mul_left (α ^ (-s.re))
    refine hScaled.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c11_zero]
    · have hn_nat : 0 < n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_nat
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn_nat,
        Real.mul_rpow hα_pos.le hn_pos.le, Real.rpow_neg hα_pos.le]
      field_simp [(Real.rpow_pos_of_pos hα_pos s.re).ne']
  have hMel := hasSum_mellin hp hs_pos hF hTermSum
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs_pos
  have hαC_ne : ((α : ℂ) ^ s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact Complex.ofReal_ne_zero.mpr hα_pos.ne' h.1
  have hScale := hMel.mul_left ((α : ℂ) ^ s / Complex.Gamma s)
  have hLHS_eq : ((α : ℂ) ^ s / Complex.Gamma s) * mellin (fun t : ℝ => (K11 t : ℂ)) s =
      ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) * K11_lambda11 s := rfl
  rw [hLHS_eq] at hScale
  have hHasL : HasSum (LSeries.term (fun n => (c11 n : ℂ)) s)
      ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s * K11_lambda11 s) := by
    refine hScale.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c11_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hα_pos.le hn_pos.le, Complex.ofReal_natCast]
      field_simp [hGamma_ne, hαC_ne]
  exact hHasL.tsum_eq.symm

end Imscribing.Millennium.TrilatticeBSD

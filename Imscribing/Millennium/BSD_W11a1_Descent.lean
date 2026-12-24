import Mathlib
import Imscribing.Millennium.BSD
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSD11a1Analytic
import Imscribing.Millennium.TrilatticeBSD11a1Global

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open Polynomial

/-- If `E(ℚ)` is `2`-divisible (`∀ P, ∃ Q, 2 • Q = P`), Northcott finiteness on
`unconditionalCanonicalHeight` forces every rational point on `W` to be torsion. -/
theorem two_divisible_forces_all_torsion
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hDiv : ∀ P : RationalPoints W, ∃ Q : RationalPoints W, (2 : ℕ) • Q = P) :
    ∀ P : RationalPoints W, P ∈ ellipticTorsionSubgroup W := by
  intro P
  let step : RationalPoints W → RationalPoints W := fun R => Classical.choose (hDiv R)
  have hstep : ∀ R, (2 : ℕ) • step R = R := fun R => Classical.choose_spec (hDiv R)
  let Q : ℕ → RationalPoints W := Nat.rec P (fun _ prev => step prev)
  have hQ_pow : ∀ n : ℕ, (2 ^ n) • Q n = P := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
        rw [pow_succ', mul_nsmul]
        change (2 ^ n) • ((2 : ℕ) • step (Q n)) = P
        rw [hstep, ih]
  have hQ_step : ∀ m d : ℕ, (2 ^ d) • Q (m + d) = Q m := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc, pow_succ', mul_nsmul]
        change (2 ^ d) • ((2 : ℕ) • step (Q (m + d))) = Q m
        rw [hstep, ih]
  let C : ℝ := unconditionalCanonicalHeight W P
  let S : Set (RationalPoints W) := {R : RationalPoints W | unconditionalCanonicalHeight W R ≤ C}
  have hMem : ∀ n : ℕ, Q n ∈ S := by
    intro n
    change unconditionalCanonicalHeight W (Q n) ≤ C
    have hE := (unconditionalNaiveHeightEstimate W).canonicalHeight_pow_two_smul n (Q n)
    change unconditionalCanonicalHeight W ((2 ^ n) • Q n) =
        (4 : ℝ) ^ n * unconditionalCanonicalHeight W (Q n) at hE
    rw [hQ_pow n] at hE
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ unconditionalCanonicalHeight W (Q n) :=
      (unconditionalNaiveHeightEstimate W).canonicalHeight_nonneg (Q n)
    calc
      unconditionalCanonicalHeight W (Q n)
          = 1 * unconditionalCanonicalHeight W (Q n) := (one_mul _).symm
      _ ≤ (4 : ℝ) ^ n * unconditionalCanonicalHeight W (Q n) :=
            mul_le_mul_of_nonneg_right h4 hnn
      _ = C := hE.symm
  have hfin : S.Finite := unconditionalCanonicalHeight_northcott W C
  letI : Fintype S := hfin.fintype
  let f : Fin (Fintype.card S + 1) → S := fun k => ⟨Q k.1, hMem k.1⟩
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hRep : ∃ m d : ℕ, 0 < d ∧ Q m = Q (m + d) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨i.1, j.1 - i.1, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact congrArg Subtype.val hEq
    · refine ⟨j.1, i.1 - j.1, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact (congrArg Subtype.val hEq).symm
  obtain ⟨m, d, hd_pos, hQeq⟩ := hRep
  have hPowQ : (2 ^ d) • Q (m + d) = Q (m + d) := (hQ_step m d).trans hQeq
  have hPowGe1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hPowGt1 : 1 < 2 ^ d := Nat.one_lt_pow hd_pos.ne' (by norm_num)
  have hAddEq : (2 ^ d - 1) • Q (m + d) + Q (m + d) = 0 + Q (m + d) := by
    calc
      (2 ^ d - 1) • Q (m + d) + Q (m + d)
          = (2 ^ d - 1) • Q (m + d) + 1 • Q (m + d) := by rw [one_nsmul]
      _ = (2 ^ d - 1 + 1) • Q (m + d) := (add_nsmul _ _ _).symm
      _ = (2 ^ d) • Q (m + d) := by rw [Nat.sub_add_cancel hPowGe1]
      _ = Q (m + d) := hPowQ
      _ = 0 + Q (m + d) := (zero_add _).symm
  have hTorsQ : Q (m + d) ∈ ellipticTorsionSubgroup W :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ d - 1, by omega, add_right_cancel hAddEq⟩
  rw [← hQ_pow (m + d)]
  exact (ellipticTorsionSubgroup W).nsmul_mem hTorsQ (2 ^ (m + d))

/-- `Nat.card (E_mod_pn W 2 1) = 1` implies `E(ℚ)` is `2`-divisible. -/
theorem two_divisible_of_card_eq_one
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hCard : Nat.card (E_mod_pn W 2 1) = 1) :
    ∀ P : RationalPoints W, ∃ Q : RationalPoints W, (2 : ℕ) • Q = P := by
  have hFin : Finite (E_mod_pn W 2 1) := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype (E_mod_pn W 2 1) := Fintype.ofFinite _
  have hFCard : Fintype.card (E_mod_pn W 2 1) = 1 := by
    simpa [Nat.card_eq_fintype_card] using hCard
  have hSub : Subsingleton (E_mod_pn W 2 1) := Fintype.card_le_one_iff_subsingleton.mp hFCard.le
  intro P
  have h0 : (QuotientAddGroup.mk 0 : E_mod_pn W 2 1) = QuotientAddGroup.mk P := Subsingleton.elim _ _
  have hMem : P ∈ (mulByNatHom (RationalPoints W) (2 ^ 1)).range := by
    simpa only [neg_zero, zero_add] using QuotientAddGroup.eq.mp h0
  obtain ⟨Q, hQ⟩ := hMem
  refine ⟨Q, ?_⟩
  simpa [mulByNatHom] using hQ

/-- A trivial `2`-Selmer group (`|Sel₂(W)| = 1`) forces every rational point on `W`
to be torsion, with no prior Mordell–Weil assumption. -/
theorem twoSelmer_one_forces_all_torsion
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (pkg : TwoSelmerDescentPackage W)
    (hTriv : Nat.card pkg.selmer2 = 1) :
    ∀ P : RationalPoints W, P ∈ ellipticTorsionSubgroup W := by
  have hCard := pkg.twoSelmer_card_formula
  change Nat.card pkg.selmer2 =
    Nat.card (E_mod_pn W 2 1) * Nat.card (torsionByNatSubgroup pkg.Sha 2) at hCard
  rw [hTriv] at hCard
  have hMW_dvd : Nat.card (E_mod_pn W 2 1) ∣ 1 := ⟨_, hCard⟩
  have hMW1 : Nat.card (E_mod_pn W 2 1) = 1 := Nat.eq_one_of_dvd_one hMW_dvd
  exact two_divisible_forces_all_torsion W (two_divisible_of_card_eq_one W hMW1)

/-- Multiplication by `2` is bijective on `ellipticTorsionSubgroup W11a1` (`|tors| = 5`). -/
theorem W11a1_torsion_two_bijective :
    Function.Bijective (fun Q : ellipticTorsionSubgroup W11a1 => (2 : ℕ) • Q) := by
  letI : Fintype (ellipticTorsionSubgroup W11a1) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun Q₁ Q₂ h => ?_, rfl⟩
  dsimp only at h
  have hSub : (2 : ℕ) • (Q₁ - Q₂) = 0 := by
    rw [smul_sub, h, sub_self]
  have h0 : (Q₁ - Q₂).1 = 0 := W11a1_two_torsion_trivial (Q₁ - Q₂).1 (congrArg Subtype.val hSub)
  exact sub_eq_zero.mp (Subtype.ext h0)

/-- The `2`-descent cubic polynomial `X³ - 2X² + 2` for `W11a1`. -/
def W11a1_cubicPoly : Polynomial ℚ :=
  X ^ 3 - 2 * X ^ 2 + 2

theorem W11a1_cubicPoly_natDegree : W11a1_cubicPoly.natDegree = 3 := by
  have hlow : (-2 * X ^ 2 + 2 : Polynomial ℚ).natDegree < (X ^ 3 : Polynomial ℚ).natDegree := by
    rw [natDegree_X_pow]
    have hle : (-2 * X ^ 2 + 2 : Polynomial ℚ).natDegree ≤ 2 := by compute_degree!
    omega
  have heq : W11a1_cubicPoly = X ^ 3 + (-2 * X ^ 2 + 2) := by
    dsimp [W11a1_cubicPoly]; ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

theorem W11a1_cubicPoly_no_root : ∀ x : ℚ, W11a1_cubicPoly.eval x ≠ 0 := by
  intro x hx
  have hx' : x ^ 3 - 2 * x ^ 2 + 2 = 0 := by
    dsimp [W11a1_cubicPoly] at hx
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] using hx
  let a := x.num
  let b := x.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hZ : a ^ 3 - 2 * a ^ 2 * (b : ℤ) + 2 * (b : ℤ) ^ 3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.num_div_den x] at hx'
    have hmul := congrArg (fun u => u * (b : ℚ) ^ 3) hx'
    dsimp only at hmul
    rw [zero_mul] at hmul
    rw [← hmul]
    field_simp [hb_ne]
    ring
  have hbdvd : b ∣ a.natAbs ^ 3 := by
    have hdZ : (b : ℤ) ∣ a ^ 3 := ⟨2 * a ^ 2 - 2 * (b : ℤ) ^ 2, by linarith⟩
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.ofNat_dvd_left.mp hdZ
  have hcop : b.Coprime (a.natAbs ^ 3) := x.reduced.symm.pow_right 3
  have hb1 : b = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hbdvd))
  rw [hb1, Nat.cast_one, mul_one, one_pow, mul_one] at hZ
  have hprod : a.natAbs ^ 2 * (2 - a).natAbs = 2 := by
    have h1 : a ^ 2 * (2 - a) = 2 := by linarith
    have h2 := congrArg Int.natAbs h1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
  have ha2_le : a.natAbs ^ 2 ≤ 2 :=
    Nat.le_of_dvd (by norm_num) ⟨(2 - a).natAbs, hprod.symm⟩
  have ha_le : a.natAbs ≤ 1 := by nlinarith
  have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases ha_cases with h | h | h <;> rw [h] at hZ <;> norm_num at hZ

theorem W11a1_cubicPoly_irreducible : Irreducible W11a1_cubicPoly := by
  rw [irreducible_iff]
  have hdeg3 : W11a1_cubicPoly.natDegree = 3 := W11a1_cubicPoly_natDegree
  have hne0 : W11a1_cubicPoly ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg3; omega
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := fun hp => by subst hp; simp at hpq; exact hne0 hpq
    have hq0 : q ≠ 0 := fun hq => by subst hq; simp at hpq; exact hne0 hpq
    have hsum : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg3]
    have root_of_deg1 : ∀ r : Polynomial ℚ, r.natDegree = 1 → (r ∣ W11a1_cubicPoly) → False := by
      intro r hr1 hdvd
      have hrc1 : r.coeff 1 ≠ 0 := by
        rw [← hr1]
        exact leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0, natDegree_zero] at hr1; omega)
      have hs := r.as_sum_range
      rw [hr1, Finset.sum_range_succ, Finset.sum_range_one] at hs
      let α : ℚ := -(r.coeff 0) / r.coeff 1
      have hr_eval : r.eval α = 0 := by
        rw [hs]
        simp only [eval_add, eval_monomial, pow_zero, mul_one, pow_one, α]
        field_simp [hrc1]
        ring
      obtain ⟨s, hs_eq⟩ := hdvd
      have hW_eval : W11a1_cubicPoly.eval α = 0 := by
        rw [hs_eq, eval_mul, hr_eval, zero_mul]
      exact W11a1_cubicPoly_no_root α hW_eval
    by_cases hp0d : p.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hp0d]
      refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hp0 ?_)
      rw [eq_C_of_natDegree_eq_zero hp0d, hc, map_zero]
    · by_cases hq0d : q.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hq0d]
        refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hq0 ?_)
        rw [eq_C_of_natDegree_eq_zero hq0d, hc, map_zero]
      · exfalso
        have h1 : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
        rcases h1 with hp1 | hq1
        · exact root_of_deg1 p hp1 ⟨q, hpq⟩
        · exact root_of_deg1 q hq1 ⟨p, by rw [hpq, mul_comm]⟩

/-- Exact `2`-descent algebraic identity on `W11a1(ℚ)`:
for any point `(x, y)` on `W11a1`, `W11a1_cubicPoly.eval (2 * x) = 2 * (2 * y + 1)^2`. -/
theorem W11a1_two_descent_cubic_eval {x y : ℚ}
    (hns : W11a1.toAffine.Nonsingular x y) :
    W11a1_cubicPoly.eval (2 * x) = 2 * (2 * y + 1) ^ 2 := by
  have heq : y ^ 2 + y = x ^ 3 - x ^ 2 := by
    have h := (W11a1.toAffine.equation_iff x y).mp ((W11a1.toAffine.nonsingular_iff x y).mp hns).1
    simp only [W11a1] at h
    linear_combination h
  dsimp [W11a1_cubicPoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  linear_combination -8 * heq


/-- Exact `2`-division cubic in `x` for `W11a1` (`11a3`: `y^2 + y = x^3 - x^2`):
`4x^3 - 4x^2 + 1`, matching `2 * (4x^3 - 4x^2 + 1) = W11a1_cubicPoly.eval (2x)`. -/
def W11a1_divPoly2 : Polynomial ℚ :=
  4 * X ^ 3 - 4 * X ^ 2 + 1

theorem W11a1_divPoly2_eq_cubicPoly (x : ℚ) :
    2 * W11a1_divPoly2.eval x = W11a1_cubicPoly.eval (2 * x) := by
  dsimp [W11a1_divPoly2, W11a1_cubicPoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  ring

theorem W11a1_divPoly2_no_root : ∀ x : ℚ, W11a1_divPoly2.eval x ≠ 0 := by
  intro x hx
  apply W11a1_cubicPoly_no_root (2 * x)
  rw [← W11a1_divPoly2_eq_cubicPoly x, hx, mul_zero]

theorem W11a1_no_two_torsion_coord {x y : ℚ}
    (hns : W11a1.toAffine.Nonsingular x y) :
    2 * y + 1 ≠ 0 := by
  intro hy
  have h := W11a1_two_descent_cubic_eval hns
  rw [hy] at h
  norm_num at h
  exact W11a1_cubicPoly_no_root (2 * x) h

/-- Optimal strong Weil curve `11a1` (`X_0(11)` / LMFDB `11.a2`):
`y^2 + y = x^3 - x^2 - 10x - 20` (`Δ_min = -11^5`, Kodaira `I_5`, `c_11 = 5`, `Ω = 5 * L_11(1)`),
`5`-isogenous to `W11a1` (`11a3`: `y^2 + y = x^3 - x^2`, `Δ_min = -11`, `I_1`, `c_11 = 1`, `Ω = 25 * L_11(1)`). -/
def W11a1_optimal : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 1
  a₄ := -10
  a₆ := -20

theorem W11a1_optimal_Δ : W11a1_optimal.Δ = -11 ^ 5 := by
  dsimp only [W11a1_optimal, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem W11a1_optimal_c₄ : W11a1_optimal.c₄ = 496 := by
  dsimp only [W11a1_optimal, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

instance : W11a1_optimal.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, W11a1_optimal_Δ]
  norm_num

theorem W11a1_optimal_torsion_pts :
    W11a1_optimal.toAffine.Nonsingular (5 : ℚ) 5 ∧
    W11a1_optimal.toAffine.Nonsingular (5 : ℚ) (-6) ∧
    W11a1_optimal.toAffine.Nonsingular (16 : ℚ) 60 ∧
    W11a1_optimal.toAffine.Nonsingular (16 : ℚ) (-61) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨?_, ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      dsimp only [W11a1_optimal, WeierstrassCurve.toAffine]
      norm_num
    · first
      | (right; dsimp only [W11a1_optimal, WeierstrassCurve.toAffine]; norm_num)
      | (left; dsimp only [W11a1_optimal, WeierstrassCurve.toAffine]; norm_num)

/-- `2`-descent cubic for `W11a1_optimal` (`11a1`) under `X = 2x`: `X^3 - 2X^2 - 40X - 158`. -/
def W11a1_optimal_cubicPoly : Polynomial ℚ :=
  X ^ 3 - 2 * X ^ 2 - 40 * X - 158

/-- Exact `2`-division cubic in `x` for `W11a1_optimal` (`11a1`): `4x^3 - 4x^2 - 40x - 79`. -/
def W11a1_optimal_divPoly2 : Polynomial ℚ :=
  4 * X ^ 3 - 4 * X ^ 2 - 40 * X - 79

theorem W11a1_optimal_divPoly2_eq_cubicPoly (x : ℚ) :
    2 * W11a1_optimal_divPoly2.eval x = W11a1_optimal_cubicPoly.eval (2 * x) := by
  dsimp [W11a1_optimal_divPoly2, W11a1_optimal_cubicPoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

theorem W11a1_optimal_cubicPoly_natDegree : W11a1_optimal_cubicPoly.natDegree = 3 := by
  have hlow : (-2 * X ^ 2 - 40 * X - 158 : Polynomial ℚ).natDegree <
      (X ^ 3 : Polynomial ℚ).natDegree := by
    rw [natDegree_X_pow]
    have hle : (-2 * X ^ 2 - 40 * X - 158 : Polynomial ℚ).natDegree ≤ 2 := by compute_degree!
    omega
  have heq : W11a1_optimal_cubicPoly = X ^ 3 + (-2 * X ^ 2 - 40 * X - 158) := by
    dsimp [W11a1_optimal_cubicPoly]; ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

theorem W11a1_optimal_two_descent_cubic_eval {x y : ℚ}
    (hns : W11a1_optimal.toAffine.Nonsingular x y) :
    W11a1_optimal_cubicPoly.eval (2 * x) = 2 * (2 * y + 1) ^ 2 := by
  have heq : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
    have h := (W11a1_optimal.toAffine.equation_iff x y).mp
      ((W11a1_optimal.toAffine.nonsingular_iff x y).mp hns).1
    simp only [W11a1_optimal] at h
    linear_combination h
  dsimp [W11a1_optimal_cubicPoly]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  linear_combination -8 * heq

theorem W11a1_optimal_cubicPoly_no_root : ∀ x : ℚ, W11a1_optimal_cubicPoly.eval x ≠ 0 := by
  intro x hx
  have hx' : x ^ 3 - 2 * x ^ 2 - 40 * x - 158 = 0 := by
    dsimp [W11a1_optimal_cubicPoly] at hx
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] using hx
  let a := x.num
  let b := x.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hZ : a ^ 3 - 2 * a ^ 2 * (b : ℤ) - 40 * a * (b : ℤ) ^ 2 - 158 * (b : ℤ) ^ 3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← Rat.num_div_den x] at hx'
    have hmul := congrArg (fun u => u * (b : ℚ) ^ 3) hx'
    dsimp only at hmul
    rw [zero_mul] at hmul
    rw [← hmul]
    field_simp [hb_ne]
    ring
  have hbdvd : b ∣ a.natAbs ^ 3 := by
    have hdZ : (b : ℤ) ∣ a ^ 3 := ⟨2 * a ^ 2 + 40 * a * (b : ℤ) + 158 * (b : ℤ) ^ 2, by linarith⟩
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.ofNat_dvd_left.mp hdZ
  have hcop : b.Coprime (a.natAbs ^ 3) := x.reduced.symm.pow_right 3
  have hb1 : b = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hbdvd))
  rw [hb1, Nat.cast_one] at hZ
  simp only [one_pow, mul_one] at hZ
  let q : ℤ := a / 2
  have h01 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h01 with hr | hr
  · have ha : a = 2 * q := by omega
    rw [ha] at hZ
    have hpow : (2 * q) ^ 3 - 2 * (2 * q) ^ 2 - 40 * (2 * q) - 158 =
        4 * (2 * q ^ 3 - 2 * q ^ 2 - 20 * q) - 158 := by ring
    rw [hpow] at hZ
    omega
  · have ha : a = 2 * q + 1 := by omega
    rw [ha] at hZ
    have hpow : (2 * q + 1) ^ 3 - 2 * (2 * q + 1) ^ 2 - 40 * (2 * q + 1) - 158 =
        2 * (4 * q ^ 3 + 2 * q ^ 2 - 41 * q - 100) + 1 := by ring
    rw [hpow] at hZ
    omega

theorem W11a1_optimal_cubicPoly_irreducible : Irreducible W11a1_optimal_cubicPoly := by
  rw [irreducible_iff]
  have hdeg3 : W11a1_optimal_cubicPoly.natDegree = 3 := W11a1_optimal_cubicPoly_natDegree
  have hne0 : W11a1_optimal_cubicPoly ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg3; omega
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := fun hp => by subst hp; simp at hpq; exact hne0 hpq
    have hq0 : q ≠ 0 := fun hq => by subst hq; simp at hpq; exact hne0 hpq
    have hsum : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg3]
    have root_of_deg1 : ∀ r : Polynomial ℚ, r.natDegree = 1 →
        (r ∣ W11a1_optimal_cubicPoly) → False := by
      intro r hr1 hdvd
      have hrc1 : r.coeff 1 ≠ 0 := by
        rw [← hr1]
        exact leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0, natDegree_zero] at hr1; omega)
      have hs := r.as_sum_range
      rw [hr1, Finset.sum_range_succ, Finset.sum_range_one] at hs
      let α : ℚ := -(r.coeff 0) / r.coeff 1
      have hr_eval : r.eval α = 0 := by
        rw [hs]
        simp only [eval_add, eval_monomial, pow_zero, mul_one, pow_one, α]
        field_simp [hrc1]
        ring
      obtain ⟨s, hs_eq⟩ := hdvd
      have hW_eval : W11a1_optimal_cubicPoly.eval α = 0 := by
        rw [hs_eq, eval_mul, hr_eval, zero_mul]
      exact W11a1_optimal_cubicPoly_no_root α hW_eval
    by_cases hp0d : p.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hp0d]
      refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hp0 ?_)
      rw [eq_C_of_natDegree_eq_zero hp0d, hc, map_zero]
    · by_cases hq0d : q.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hq0d]
        refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hq0 ?_)
        rw [eq_C_of_natDegree_eq_zero hq0d, hc, map_zero]
      · exfalso
        have h1 : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
        rcases h1 with hp1 | hq1
        · exact root_of_deg1 p hp1 ⟨q, hpq⟩
        · exact root_of_deg1 q hq1 ⟨p, by rw [hpq, mul_comm]⟩

theorem W11a1_optimal_divPoly2_no_root : ∀ x : ℚ, W11a1_optimal_divPoly2.eval x ≠ 0 := by
  intro x hx
  apply W11a1_optimal_cubicPoly_no_root (2 * x)
  rw [← W11a1_optimal_divPoly2_eq_cubicPoly x, hx, mul_zero]

theorem W11a1_optimal_no_two_torsion_coord {x y : ℚ}
    (hns : W11a1_optimal.toAffine.Nonsingular x y) :
    2 * y + 1 ≠ 0 := by
  intro hy
  have h := W11a1_optimal_two_descent_cubic_eval hns
  rw [hy] at h
  norm_num at h
  exact W11a1_optimal_cubicPoly_no_root (2 * x) h

theorem W11a1_optimal_affine_two_torsion_trivial
    (P : W11a1_optimal.toAffine.Point) (h2 : (2 : ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => exact WeierstrassCurve.Affine.Point.zero_def.symm
  | @some x y hns =>
      exfalso
      rw [two_nsmul] at h2
      have hP := eq_neg_of_add_eq_zero_left h2
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hP
      have hy : y = -y - 1 := by
        simpa [WeierstrassCurve.Affine.negY, W11a1_optimal, WeierstrassCurve.toAffine] using hP.2
      exact W11a1_optimal_no_two_torsion_coord hns (by linarith)


/-- Modulo `11`, the unique singular point on `W11a1` (`11a3`: `y^2 + y = x^3 - x^2`) is `(8, 5)`. -/
theorem W11a3_unique_singular_mod_11 (x y : ZMod 11)
    (heq : y ^ 2 + y = x ^ 3 - x ^ 2)
    (hdy : 2 * y + 1 = 0)
    (hdx : 3 * x ^ 2 - 2 * x = 0) :
    x = 8 ∧ y = 5 := by
  revert x y heq hdy hdx
  decide

/-- No `ℤ_[11]`-integral point on `W11a1` (`11a3`: `y^2 + y = x^3 - x^2`) reduces to `(8, 5) mod 11`:
substituting `x = 8 + 11u, y = 5 + 11v` yields `(y^2 + y) - (x^3 - x^2) ≡ -38 * 11 (mod 121)`.
Thus `E_{11a3}(ℚ_[11]) = E_{11a3}^0(ℚ_[11])` and `c₁₁(11a3) = 1` (Kodaira `I_1`). -/
theorem W11a3_no_singular_padic_reduction
    [Fact (Nat.Prime 11)]
    {x y u v : ℤ_[11]}
    (heq : y ^ 2 + y = x ^ 3 - x ^ 2)
    (hx : x = 8 + 11 * u)
    (hy : y = 5 + 11 * v) :
    False := by
  have h11_norm : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by
    have hcoe : ((11 : ℤ_[11]) : ℚ_[11]) = (11 : ℚ_[11]) :=
      map_ofNat (algebraMap ℤ_[11] ℚ_[11]) 11
    change ‖((11 : ℤ_[11]) : ℚ_[11])‖ = (11 : ℝ)⁻¹
    rw [hcoe]
    simpa using (Padic.norm_p (p := 11))
  have h11_ne : (11 : ℤ_[11]) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h11_norm
    norm_num at h11_norm
  have hId :
      (y ^ 2 + y) - (x ^ 3 - x ^ 2) =
        11 * (-38 + 11 * (v + v ^ 2 - 16 * u - 23 * u ^ 2 - 11 * u ^ 3)) := by
    rw [hx, hy]
    ring
  have hLHS : (y ^ 2 + y) - (x ^ 3 - x ^ 2) = 0 := sub_eq_zero.mpr heq
  rw [hLHS] at hId
  have hFac : -38 + 11 * (v + v ^ 2 - 16 * u - 23 * u ^ 2 - 11 * u ^ 3) = 0 :=
    (mul_eq_zero.mp hId.symm).resolve_left h11_ne
  let w : ℤ_[11] := v + v ^ 2 - 16 * u - 23 * u ^ 2 - 11 * u ^ 3
  have h38 : (38 : ℤ_[11]) = 11 * w := by
    change -38 + 11 * w = 0 at hFac
    linear_combination -hFac
  have hOne : (1 : ℤ_[11]) = 11 * (9 * w - 31) := by
    calc
      (1 : ℤ_[11]) = 9 * 38 - 31 * 11 := by norm_num
      _ = 9 * (11 * w) - 31 * 11 := by rw [h38]
      _ = 11 * (9 * w - 31) := by ring
  have hNorm1 : (1 : ℝ) = (11 : ℝ)⁻¹ * ‖9 * w - 31‖ := by
    have hn := congrArg (fun z : ℤ_[11] => ‖z‖) hOne
    simpa [norm_one, norm_mul, h11_norm] using hn
  have hLe : ‖9 * w - 31‖ ≤ 1 := PadicInt.norm_le_one _
  have hAbs : (1 : ℝ) ≤ (11 : ℝ)⁻¹ := by
    calc
      (1 : ℝ) = (11 : ℝ)⁻¹ * ‖9 * w - 31‖ := hNorm1
      _ ≤ (11 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hLe (by norm_num)
      _ = (11 : ℝ)⁻¹ := mul_one _
  norm_num at hAbs


/-- Exact rank-0 BSD arithmetic volume on `W11a1_optimal` (`11a1`: `y^2 + y = x^3 - x^2 - 10x - 20`,
Kodaira `I_5`, `c₁₁ = 5`, `|E_tors| = 5`, `|Sha| = 1`): `V_{11a1} = Ω · 1 · 1 · 5 / 5² = Ω / 5`. -/
theorem W11a1_optimal_arithmeticVolume_eq_period_div_five
    (d : BSDArithmeticFactors 0)
    (hBad : d.badPrimes = {11})
    (hSha : d.shaOrder = 1)
    (hTam11 : d.tamagawaNumber 11 = 5)
    (hTor : d.torsionOrder = 5) :
    d.arithmeticVolume = d.realPeriod / 5 := by
  have hreg : d.regulator = 1 := by
    unfold BSDArithmeticFactors.regulator
    rw [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  have htam : d.tamagawaProduct = 5 := by
    unfold BSDArithmeticFactors.tamagawaProduct
    rw [hBad, Finset.prod_singleton, hTam11]
    norm_num
  unfold BSDArithmeticFactors.arithmeticVolume
  rw [hreg, hSha, htam, hTor]
  norm_num
  ring

end Imscribing.Millennium.TrilatticeBSD

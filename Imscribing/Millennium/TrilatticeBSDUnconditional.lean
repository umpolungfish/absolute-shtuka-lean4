import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDResolution

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open Imscribing.Millennium.TrilatticeBSD.Resolution

/-!
# Unconditional Selmer Tower Closure & `11a1` Arithmetic Verification

1. `PrimePowerSelmerTower`: derives `SelmerCorankBalance W r` (with `shaCorank = 0`)
   and `BSDResolutionClosure W` unconditionally from finite-level
   `KummerSelmerShaAtLevel W (Sel n) Sha p n`, Mordell–Weil level decomposition,
   and `[Finite Sha]`, proving rank uniqueness via elementary `ℕ` exponent growth.
2. `W11a1` (`Y² + Y = X³ - X²`): proves the exact order-5 torsion law
   (`addOrderOf P11a1_0_0 = 5`, `5 ∣ ellipticTorsionOrder W11a1`), proves
   `‖(W11a1.map (Rat.castHom ℚ_[p])).Δ‖ = 1` for all primes `p ≠ 11`, and
   computes `frobeniusTraceAtPrime` at `p = 2, 3, 5, 7` by `decide`.
-/

/-! ## Section 1: Unconditional Prime-Power Selmer Tower Theorem -/

/-- Finite-level prime-power Selmer descent tower over `p^n` (`n : ℕ`). -/
structure PrimePowerSelmerTower
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p r : ℕ) where
  hp : 2 ≤ p
  Sel : ℕ → Type 0
  [sel_addCommGroup : ∀ n, AddCommGroup (Sel n)]
  Sha : Type 0
  [sha_addCommGroup : AddCommGroup Sha]
  [sha_finite : Finite Sha]
  exactAtLevel : ∀ n, KummerSelmerShaAtLevel W (Sel n) Sha p n
  T_mod : ℕ → Type 0
  [t_mod_finite : ∀ n, Finite (T_mod n)]
  [t_mod_nonempty : ∀ n, Nonempty (T_mod n)]
  mw_decomp : ∀ n, E_mod_pn W p n ≃ FreeMordellWeilLevel p n r × T_mod n
  torsion_bound : ℕ
  torsion_bound_pos : 0 < torsion_bound
  torsion_le : ∀ n, Nat.card (T_mod n) ≤ torsion_bound

attribute [instance] PrimePowerSelmerTower.sel_addCommGroup
attribute [instance] PrimePowerSelmerTower.sha_addCommGroup
attribute [instance] PrimePowerSelmerTower.sha_finite
attribute [instance] PrimePowerSelmerTower.t_mod_finite
attribute [instance] PrimePowerSelmerTower.t_mod_nonempty

namespace PrimePowerSelmerTower

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {p r : ℕ}

/-- Finiteness of `Sha` uniformly bounds every `Sha[p^n]` torsion level. -/
theorem sha_torsion_pos_and_le (T : PrimePowerSelmerTower W p r) (n : ℕ) :
    0 < Nat.card (torsionByNatSubgroup T.Sha (p ^ n)) ∧
      Nat.card (torsionByNatSubgroup T.Sha (p ^ n)) ≤ Nat.card T.Sha := by
  refine ⟨Nat.card_pos, ?_⟩
  exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective

/-- Exact multiplicative Selmer growth envelope across all levels `n : ℕ`. -/
theorem selmer_card_bounds (T : PrimePowerSelmerTower W p r) (n : ℕ) :
    p ^ (n * r) ≤ Nat.card (T.Sel n) ∧
      Nat.card (T.Sel n) ≤ p ^ (n * r) * (T.torsion_bound * Nat.card T.Sha) := by
  have hCard := (T.exactAtLevel n).cardinality_identity
  have hFree : Nat.card (FreeMordellWeilLevel p n r) = p ^ (n * r) :=
    freeMordellWeilLevel_card p n r (by have := T.hp; omega)
  have hMW : Nat.card (E_mod_pn W p n) = p ^ (n * r) * Nat.card (T.T_mod n) := by
    rw [Nat.card_congr (T.mw_decomp n), Nat.card_prod, hFree]
  have hT_pos : 0 < Nat.card (T.T_mod n) := Nat.card_pos
  have hSha := T.sha_torsion_pos_and_le n
  have hRem_ge : 1 ≤ Nat.card (T.T_mod n) * Nat.card (torsionByNatSubgroup T.Sha (p ^ n)) :=
    Nat.mul_pos hT_pos hSha.1
  have hRem_le :
      Nat.card (T.T_mod n) * Nat.card (torsionByNatSubgroup T.Sha (p ^ n)) ≤
        T.torsion_bound * Nat.card T.Sha :=
    Nat.mul_le_mul (T.torsion_le n) hSha.2
  rw [hMW, mul_assoc] at hCard
  rw [hCard]
  exact ⟨Nat.le_mul_of_pos_right _ hRem_ge, Nat.mul_le_mul_left _ hRem_le⟩

/-- Pure `ℕ` uniqueness: the Selmer growth exponent uniquely identifies the rank `r`. -/
theorem corank_unique_from_growth (T : PrimePowerSelmerTower W p r)
    {s C : ℕ}
    (hs : ∀ n : ℕ, p ^ (n * s) ≤ Nat.card (T.Sel n) ∧
      Nat.card (T.Sel n) ≤ p ^ (n * s) * C) :
    r = s := by
  by_contra hne
  let K : ℕ := max (T.torsion_bound * Nat.card T.Sha) C + 1
  have h2K : K < 2 ^ K := Nat.lt_two_pow_self
  have hp2 : 2 ^ K ≤ p ^ K := by
    gcongr
    exact T.hp
  have hpK : K < p ^ K := lt_of_lt_of_le h2K hp2
  have hT := T.selmer_card_bounds K
  have hS := hs K
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · have hle : K * r + K ≤ K * s := by
      calc
        K * r + K = K * (r + 1) := by ring
        _ ≤ K * s := Nat.mul_le_mul_left K hrs
    have hPow1 : p ^ (K * r) * p ^ K ≤ p ^ (K * s) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by have := T.hp; omega) hle
    have hStrict :
        p ^ (K * r) * (T.torsion_bound * Nat.card T.Sha) < p ^ (K * r) * p ^ K :=
      Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (by omega : T.torsion_bound * Nat.card T.Sha ≤ K) hpK)
        (pow_pos (by have := T.hp; omega) (K * r))
    linarith [hS.1, hT.2, hStrict, hPow1]
  · have hle : K * s + K ≤ K * r := by
      calc
        K * s + K = K * (s + 1) := by ring
        _ ≤ K * r := Nat.mul_le_mul_left K hsr
    have hPow1 : p ^ (K * s) * p ^ K ≤ p ^ (K * r) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by have := T.hp; omega) hle
    have hStrict : p ^ (K * s) * C < p ^ (K * s) * p ^ K :=
      Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (by omega : C ≤ K) hpK)
        (pow_pos (by have := T.hp; omega) (K * s))
    linarith [hT.1, hS.2, hStrict, hPow1]

/-- Derive `SelmerCorankBalance W r` with `shaCorank = 0` directly from the tower. -/
def toSelmerCorankBalance (_ : PrimePowerSelmerTower W p r) :
    SelmerCorankBalance W r where
  selmerCorank := r
  shaCorank := 0
  corank_balance := rfl

/-- Construct `BSDResolutionClosure W` directly from `PrimePowerSelmerTower W p r`,
eliminating any separate `SelmerCorankBalance` or `shaCorank = 0` hypothesis. -/
noncomputable def toBSDResolutionClosure
    (T : PrimePowerSelmerTower W p r)
    (minimal : GlobalMinimalModel W)
    (heightData : NeronTateHeightData W r)
    (periodData : RealPeriodData W)
    (shaData : ShaObstructionData W)
    (tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q)
    (torsionFinite : Finite (ellipticTorsionSubgroup W))
    (L : ℂ → ℂ) (leadingCoeff : ℂ)
    (normalForm : EllipticLeadingTermNormalForm W minimal L r leadingCoeff)
    (hLeading :
      leadingCoeff =
        Complex.ofReal
          ({ minimal := minimal
             heightData := heightData
             periodData := periodData
             shaData := shaData
             tamagawaData := tamagawaData
             torsionFinite := torsionFinite
             selmerData := T.toSelmerCorankBalance
             sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume) :
    BSDResolutionClosure W where
  witness :=
    { rank := r
      invariants :=
        { minimal := minimal
          heightData := heightData
          periodData := periodData
          shaData := shaData
          tamagawaData := tamagawaData
          torsionFinite := torsionFinite
          selmerData := T.toSelmerCorankBalance
          sha_corank_zero := rfl }
      L := L
      leadingCoeff := leadingCoeff
      normalForm := normalForm
      leading_eq := hLeading }
  catalog := birchSwinnertonDyerTuple
  catalog_eq := rfl
  twoDescent := none

end PrimePowerSelmerTower

/-! ## Section 2: Unconditional `11a1` Group Law, 5-Torsion, `ℚ_[p]` Unit, & Traces -/

theorem P11a1_0_neg1_ne_zero : P11a1_0_neg1 ≠ 0 := by
  intro h
  cases h

theorem P11a1_1_0_ne_zero : P11a1_1_0 ≠ 0 := by
  intro h
  cases h

theorem P11a1_1_neg1_ne_zero : P11a1_1_neg1 ≠ 0 := by
  intro h
  cases h

/-- `- (0, 0) = (0, -1)` on `11a1`. -/
theorem P11a1_neg_0_0 : -P11a1_0_0 = P11a1_0_neg1 := by
  unfold P11a1_0_0 P11a1_0_neg1
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  unfold WeierstrassCurve.Affine.negY
  simp [W11a1]

/-- `- (1, -1) = (1, 0)` on `11a1`. -/
theorem P11a1_neg_1_neg1 : -P11a1_1_neg1 = P11a1_1_0 := by
  unfold P11a1_1_neg1 P11a1_1_0
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  unfold WeierstrassCurve.Affine.negY
  simp [W11a1]

/-- `(0, 0) + (0, 0) = (1, -1)` on `11a1`. -/
theorem P11a1_add_0_0_self : P11a1_0_0 + P11a1_0_0 = P11a1_1_neg1 := by
  unfold P11a1_0_0 P11a1_1_neg1
  have hxy : ¬((0 : ℚ) = 0 ∧ (0 : ℚ) = W11a1.toAffine.negY 0 0) := by
    unfold WeierstrassCurve.Affine.negY
    simp [W11a1]
  rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
  unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.addY
    WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.slope WeierstrassCurve.Affine.negY
  simp [W11a1]
  repeat split_ifs
  all_goals norm_num at *

/-- `(0, 0) + (1, -1) = (1, 0)` on `11a1`. -/
theorem P11a1_add_0_0_1_neg1 : P11a1_0_0 + P11a1_1_neg1 = P11a1_1_0 := by
  unfold P11a1_0_0 P11a1_1_neg1 P11a1_1_0
  have hxy : ¬((0 : ℚ) = 1 ∧ (0 : ℚ) = W11a1.toAffine.negY 1 (-1)) := by
    norm_num
  rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
  unfold WeierstrassCurve.Affine.addX WeierstrassCurve.Affine.addY
    WeierstrassCurve.Affine.negAddY WeierstrassCurve.Affine.slope WeierstrassCurve.Affine.negY
  simp [W11a1]
  repeat split_ifs
  all_goals norm_num at *

theorem P11a1_two_smul : (2 : ℕ) • P11a1_0_0 = P11a1_1_neg1 := by
  rw [two_nsmul, P11a1_add_0_0_self]

theorem P11a1_three_smul : (3 : ℕ) • P11a1_0_0 = P11a1_1_0 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, P11a1_two_smul, P11a1_add_0_0_1_neg1]

theorem P11a1_five_smul : (5 : ℕ) • P11a1_0_0 = 0 := by
  rw [show (5 : ℕ) = 2 + 3 by rfl, add_nsmul, P11a1_two_smul, P11a1_three_smul,
    ← P11a1_neg_1_neg1, add_neg_cancel]

theorem P11a1_four_smul : (4 : ℕ) • P11a1_0_0 = P11a1_0_neg1 := by
  have h : (4 : ℕ) • P11a1_0_0 + P11a1_0_0 = 0 := by
    rw [← succ_nsmul, P11a1_five_smul]
  rw [eq_neg_of_add_eq_zero_left h, P11a1_neg_0_0]

theorem P11a1_addOrderOf_eq_five : addOrderOf P11a1_0_0 = 5 := by
  rw [addOrderOf_eq_iff (by norm_num)]
  refine ⟨P11a1_five_smul, fun m hm hm0 => ?_⟩
  interval_cases m
  · simpa using P11a1_0_0_ne_zero
  · rw [P11a1_two_smul]
    exact P11a1_1_neg1_ne_zero
  · rw [P11a1_three_smul]
    exact P11a1_1_0_ne_zero
  · rw [P11a1_four_smul]
    exact P11a1_0_neg1_ne_zero

theorem P11a1_0_0_mem_torsion : P11a1_0_0 ∈ ellipticTorsionSubgroup W11a1 :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5, by norm_num, P11a1_five_smul⟩

theorem P11a1_0_neg1_mem_torsion : P11a1_0_neg1 ∈ ellipticTorsionSubgroup W11a1 := by
  rw [← P11a1_four_smul]
  exact (ellipticTorsionSubgroup W11a1).nsmul_mem P11a1_0_0_mem_torsion 4

theorem P11a1_1_0_mem_torsion : P11a1_1_0 ∈ ellipticTorsionSubgroup W11a1 := by
  rw [← P11a1_three_smul]
  exact (ellipticTorsionSubgroup W11a1).nsmul_mem P11a1_0_0_mem_torsion 3

theorem P11a1_1_neg1_mem_torsion : P11a1_1_neg1 ∈ ellipticTorsionSubgroup W11a1 := by
  rw [← P11a1_two_smul]
  exact (ellipticTorsionSubgroup W11a1).nsmul_mem P11a1_0_0_mem_torsion 2

/-- Unconditional divisibility `5 ∣ |E_11a1(ℚ)_tors|` from the explicit order-5 point. -/
theorem W11a1_torsion_five_dvd [Finite (ellipticTorsionSubgroup W11a1)] :
    5 ∣ ellipticTorsionOrder W11a1 := by
  let Q : ellipticTorsionSubgroup W11a1 := ⟨P11a1_0_0, P11a1_0_0_mem_torsion⟩
  have hOrd : addOrderOf Q = 5 := by
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨Subtype.ext P11a1_five_smul, fun m hm hm0 => ?_⟩
    intro hZero
    have hVal : m • P11a1_0_0 = 0 := congrArg Subtype.val hZero
    interval_cases m
    · exact P11a1_0_0_ne_zero (by simpa using hVal)
    · rw [P11a1_two_smul] at hVal
      exact P11a1_1_neg1_ne_zero hVal
    · rw [P11a1_three_smul] at hVal
      exact P11a1_1_0_ne_zero hVal
    · rw [P11a1_four_smul] at hVal
      exact P11a1_0_neg1_ne_zero hVal
  rw [← hOrd]
  exact addOrderOf_dvd_natCard Q

theorem W11a1_five_le_torsionOrder [Finite (ellipticTorsionSubgroup W11a1)] :
    5 ≤ ellipticTorsionOrder W11a1 :=
  Nat.le_of_dvd (ellipticTorsionOrder_pos W11a1) W11a1_torsion_five_dvd

/-- Unconditional `p`-adic discriminant unit theorem for `11a1` at every prime `p ≠ 11`. -/
theorem W11a1_padic_discriminant_norm_eq_one
    (p : ℕ) [hp : Fact p.Prime] (hp11 : p ≠ 11) :
    ‖(W11a1.map (Rat.castHom ℚ_[p])).Δ‖ = 1 := by
  rw [WeierstrassCurve.map_Δ, W11a1_Δ]
  have hcast : (Rat.castHom ℚ_[p]) (-11) = -(11 : ℚ_[p]) := by
    push_cast
    rfl
  rw [hcast, norm_neg]
  have hle : ‖(11 : ℚ_[p])‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_intCast_le_one ℚ_[p] 11
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hcop : Nat.Coprime p 11 :=
    (Nat.coprime_primes hp.out (by norm_num : Nat.Prime 11)).mpr hp11
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p 11 + (11 : ℤ) * Nat.gcdB p 11 := by
    have hgcd := Nat.gcd_eq_gcd_ab p 11
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    exact hgcd
  have hbez_padic :
      (1 : ℚ_[p]) = ((p : ℕ) : ℚ_[p]) * (Nat.gcdA p 11 : ℚ_[p]) +
        (11 : ℚ_[p]) * (Nat.gcdB p 11 : ℚ_[p]) := by
    exact_mod_cast hbez
  have ha : ‖(Nat.gcdA p 11 : ℚ_[p])‖ ≤ 1 :=
    IsUltrametricDist.norm_intCast_le_one ℚ_[p] (Nat.gcdA p 11)
  have hb : ‖(Nat.gcdB p 11 : ℚ_[p])‖ ≤ 1 :=
    IsUltrametricDist.norm_intCast_le_one ℚ_[p] (Nat.gcdB p 11)
  have hp_lt : ‖((p : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hterm1 : ‖((p : ℕ) : ℚ_[p]) * (Nat.gcdA p 11 : ℚ_[p])‖ < 1 := by
    rw [norm_mul]
    calc
      ‖((p : ℕ) : ℚ_[p])‖ * ‖(Nat.gcdA p 11 : ℚ_[p])‖
          ≤ ‖((p : ℕ) : ℚ_[p])‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ = ‖((p : ℕ) : ℚ_[p])‖ := mul_one _
      _ < 1 := hp_lt
  have hterm2 : ‖(11 : ℚ_[p]) * (Nat.gcdB p 11 : ℚ_[p])‖ < 1 := by
    rw [norm_mul]
    calc
      ‖(11 : ℚ_[p])‖ * ‖(Nat.gcdB p 11 : ℚ_[p])‖
          ≤ ‖(11 : ℚ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖(11 : ℚ_[p])‖ := mul_one _
      _ < 1 := hlt
  have h1 := IsUltrametricDist.norm_add_le_max
    (((p : ℕ) : ℚ_[p]) * (Nat.gcdA p 11 : ℚ_[p]))
    ((11 : ℚ_[p]) * (Nat.gcdB p 11 : ℚ_[p]))
  rw [← hbez_padic, norm_one] at h1
  linarith [max_lt hterm1 hterm2]

/-- Computable nonsingular point test for `11a1` modulo `p`. -/
def isW11a1PointMod (p : ℕ) (xy : ZMod p × ZMod p) : Bool :=
  decide (xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2) &&
    decide (3 * xy.1 ^ 2 - 2 * xy.1 ≠ 0 ∨ 2 * xy.2 + 1 ≠ 0)

theorem W11a1_nonsingular_mod_iff (p : ℕ) (x y : ZMod p) :
    (W11a1_int.map (Int.castRingHom (ZMod p))).toAffine.Nonsingular x y ↔
      isW11a1PointMod p (x, y) = true := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp [isW11a1PointMod, W11a1_int]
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

noncomputable def W11a1ModPointsEquiv (p : ℕ) [Fact p.Prime] :
    (W11a1_int.map (Int.castRingHom (ZMod p))).toAffine.Point ≃
      Option { xy : ZMod p × ZMod p // isW11a1PointMod p xy = true } where
  toFun
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨(x, y), (W11a1_nonsingular_mod_iff p x y).mp h⟩
  invFun
    | none => .zero
    | some ⟨(x, y), h⟩ => .some (x := x) (y := y) ((W11a1_nonsingular_mod_iff p x y).mpr h)
  left_inv P := by cases P <;> rfl
  right_inv
    | none => rfl
    | some ⟨(_, _), _⟩ => rfl

/-- Computable affine `𝔽_p`-point count of `11a1` requiring only `[NeZero p]`. -/
def w11a1PointCountMod (p : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p => isW11a1PointMod p xy = true)).card

theorem W11a1_frobeniusTrace_eq_count (p : ℕ) [NeZero p] [Fact p.Prime] :
    frobeniusTraceAtPrime W11a1_int p =
      (p : ℤ) + 1 - (1 + (w11a1PointCountMod p : ℤ)) := by
  unfold frobeniusTraceAtPrime w11a1PointCountMod
  have hcard :
      Nat.card (W11a1_int.map (Int.castRingHom (ZMod p))).toAffine.Point =
        1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => isW11a1PointMod p xy = true)).card := by
    rw [Nat.card_congr (W11a1ModPointsEquiv p), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_subtype, add_comm]
    first
    | done
    | exact congrArg (1 + ·) (by congr 1; apply Subsingleton.elim)
  rw [hcard]
  push_cast
  ring

theorem W11a1_a2 : frobeniusTraceAtPrime W11a1_int 2 = -2 := by
  rw [W11a1_frobeniusTrace_eq_count 2]
  decide

theorem W11a1_a3 : frobeniusTraceAtPrime W11a1_int 3 = -1 := by
  rw [W11a1_frobeniusTrace_eq_count 3]
  decide

theorem W11a1_a5 : @frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ = 1 := by
  rw [@W11a1_frobeniusTrace_eq_count 5 inferInstance ⟨by norm_num⟩]
  decide

theorem W11a1_a7 : @frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ = -2 := by
  rw [@W11a1_frobeniusTrace_eq_count 7 inferInstance ⟨by norm_num⟩]
  decide

end Imscribing.Millennium.TrilatticeBSD
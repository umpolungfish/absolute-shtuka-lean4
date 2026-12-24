import Mathlib
import Imscribing.Millennium.TrilatticeBSD

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

/-!
# Arithmetic Substrate for Trilattice BSD

This module instantiates the concrete arithmetic components feeding
`EllipticCurveBSDInvariants` and `BSDInvariantReentrantData`:
1. Naive height (`rawXHeight`, `symNaiveHeight`), Tate's telescoping
   canonical height `canonicalHeight`, parallelogram identity, bilinear
   Néron–Tate pairing `ntPairing`, torsion vanishing, and constructor
   `toNeronTateHeightData`.
2. Unconditional rank-0 `rankZeroNeronTateHeightData` and concrete
   curve `11a1` (`y^2 + y = x^3 - x^2`, `Δ = -11`, `badPrimes = {11}`,
   explicit nonsingular affine torsion points).
3. Concrete 2-descent package `TwoSelmerDescentPackage` binding
   `E(ℚ)/2E(ℚ)` to `localSelmerSubgroup` and `KummerSelmerShaAtLevel`.
-/

/-! ## Section 1: Naive & Canonical Néron–Tate Heights on `W.toAffine.Point` -/

/-- Logarithmic Weil height of the `x`-coordinate on `W.toAffine.Point`. -/
noncomputable def rawXHeight (W : WeierstrassCurve ℚ) (P : RationalPoints W) : ℝ :=
  match P with
  | .zero => 0
  | .some (x := x) _ => Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

theorem rawXHeight_zero (W : WeierstrassCurve ℚ) :
    rawXHeight W .zero = 0 :=
  rfl

theorem rawXHeight_nonneg (W : WeierstrassCurve ℚ) (P : RationalPoints W) :
    0 ≤ rawXHeight W P := by
  cases P with
  | zero => exact le_rfl
  | some _ =>
      dsimp only [rawXHeight]
      exact Real.log_nonneg
        (Nat.one_le_cast.mpr (le_trans (Nat.pos_of_ne_zero (Rat.den_nz _)) (le_max_right _ _)))

/-- Negation-symmetrized naive logarithmic height on `E(ℚ)`. -/
noncomputable def symNaiveHeight (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) : ℝ :=
  (rawXHeight W P + rawXHeight W (-P)) / 2

theorem symNaiveHeight_zero (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    symNaiveHeight W 0 = 0 := by
  unfold symNaiveHeight
  have h0 : (0 : RationalPoints W) = .zero := rfl
  rw [neg_zero, h0, rawXHeight_zero]
  norm_num

theorem symNaiveHeight_neg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    symNaiveHeight W (-P) = symNaiveHeight W P := by
  unfold symNaiveHeight
  rw [neg_neg, add_comm]

theorem symNaiveHeight_nonneg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    0 ≤ symNaiveHeight W P := by
  unfold symNaiveHeight
  linarith [rawXHeight_nonneg W P, rawXHeight_nonneg W (-P)]

/-- Quadratic discrepancy bounds for a naive height function on `E(ℚ)`. -/
structure NaiveHeightQuadEstimate (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  h : RationalPoints W → ℝ
  h_zero : h 0 = 0
  h_neg : ∀ P, h (-P) = h P
  h_nonneg : ∀ P, 0 ≤ h P
  doublingBound : ℝ
  doublingBound_nonneg : 0 ≤ doublingBound
  doubling_diff : ∀ P, |h ((2 : ℕ) • P) - 4 * h P| ≤ doublingBound
  parallelogramBound : ℝ
  parallelogramBound_nonneg : 0 ≤ parallelogramBound
  parallelogram_diff :
    ∀ P Q, |h (P + Q) + h (P - Q) - 2 * h P - 2 * h Q| ≤ parallelogramBound

/-- Promote raw `x`-height discrepancy bounds to `symNaiveHeight`. -/
def symNaiveHeightQuadEstimate (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C2 Cpar : ℝ) (hC2 : 0 ≤ C2) (hCpar : 0 ≤ Cpar)
    (hDouble : ∀ P : RationalPoints W, |rawXHeight W ((2 : ℕ) • P) - 4 * rawXHeight W P| ≤ C2)
    (hPar : ∀ P Q : RationalPoints W,
      |rawXHeight W (P + Q) + rawXHeight W (P - Q) - 2 * rawXHeight W P - 2 * rawXHeight W Q| ≤ Cpar) :
    NaiveHeightQuadEstimate W where
  h := symNaiveHeight W
  h_zero := symNaiveHeight_zero W
  h_neg := symNaiveHeight_neg W
  h_nonneg := symNaiveHeight_nonneg W
  doublingBound := C2
  doublingBound_nonneg := hC2
  doubling_diff P := by
    unfold symNaiveHeight
    have h2neg : (2 : ℕ) • (-P) = -((2 : ℕ) • P) := by
      rw [two_nsmul, two_nsmul]
      abel
    have h1 := hDouble P
    have h2 := hDouble (-P)
    rw [h2neg] at h2
    have hsplit :
        (rawXHeight W ((2 : ℕ) • P) + rawXHeight W (-((2 : ℕ) • P))) / 2 -
          4 * ((rawXHeight W P + rawXHeight W (-P)) / 2) =
        ((rawXHeight W ((2 : ℕ) • P) - 4 * rawXHeight W P) +
          (rawXHeight W (-((2 : ℕ) • P)) - 4 * rawXHeight W (-P))) / 2 := by
      ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le
      (rawXHeight W ((2 : ℕ) • P) - 4 * rawXHeight W P)
      (rawXHeight W (-((2 : ℕ) • P)) - 4 * rawXHeight W (-P))
    linarith
  parallelogramBound := Cpar
  parallelogramBound_nonneg := hCpar
  parallelogram_diff P Q := by
    unfold symNaiveHeight
    have hadd : (-P) + (-Q) = -(P + Q) := by abel
    have hsub : (-P) - (-Q) = -(P - Q) := by abel
    have h1 := hPar P Q
    have h2 := hPar (-P) (-Q)
    rw [hadd, hsub] at h2
    have hsplit :
        (rawXHeight W (P + Q) + rawXHeight W (-(P + Q))) / 2 +
          (rawXHeight W (P - Q) + rawXHeight W (-(P - Q))) / 2 -
          2 * ((rawXHeight W P + rawXHeight W (-P)) / 2) -
          2 * ((rawXHeight W Q + rawXHeight W (-Q)) / 2) =
        ((rawXHeight W (P + Q) + rawXHeight W (P - Q) - 2 * rawXHeight W P - 2 * rawXHeight W Q) +
          (rawXHeight W (-(P + Q)) + rawXHeight W (-(P - Q)) -
            2 * rawXHeight W (-P) - 2 * rawXHeight W (-Q))) / 2 := by
      ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le
      (rawXHeight W (P + Q) + rawXHeight W (P - Q) - 2 * rawXHeight W P - 2 * rawXHeight W Q)
      (rawXHeight W (-(P + Q)) + rawXHeight W (-(P - Q)) -
        2 * rawXHeight W (-P) - 2 * rawXHeight W (-Q))
    linarith

namespace NaiveHeightQuadEstimate

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

private theorem nsmul_neg_pt (m : ℕ) (P : RationalPoints W) :
    m • (-P) = -(m • P) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      abel

/-- `k`-th telescoping increment in Tate's canonical height series. -/
noncomputable def tateTerm (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) (k : ℕ) : ℝ :=
  (E.h ((2 ^ (k + 1)) • P) - 4 * E.h ((2 ^ k) • P)) / (4 : ℝ) ^ (k + 1)

theorem tateTerm_norm_le (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) (k : ℕ) :
    ‖tateTerm E P k‖ ≤ (E.doublingBound / 4) * ((1 / 4 : ℝ) ^ k) := by
  unfold tateTerm
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1))]
  have h2 : (2 ^ (k + 1)) • P = (2 : ℕ) • ((2 ^ k) • P) := by
    rw [pow_succ, mul_nsmul]
  rw [h2]
  have hle := E.doubling_diff ((2 ^ k) • P)
  calc
    |E.h ((2 : ℕ) • ((2 ^ k) • P)) - 4 * E.h ((2 ^ k) • P)| / (4 : ℝ) ^ (k + 1)
        ≤ E.doublingBound / (4 : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right hle (by positivity)
    _ = (E.doublingBound / 4) * ((1 / 4 : ℝ) ^ k) := by
          have h4ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          rw [pow_succ (4 : ℝ) k, one_div, inv_pow]
          field_simp

theorem tateTerm_summable (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    Summable (tateTerm E P) := by
  have hgeom : Summable (fun k : ℕ => (E.doublingBound / 4) * ((1 / 4 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_norm_bounded hgeom (tateTerm_norm_le E P)

/-- Néron–Tate canonical height `ĥ(P) = lim_{N→∞} h(2^N P) / 4^N`. -/
noncomputable def canonicalHeight (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) : ℝ :=
  E.h P + ∑' k : ℕ, tateTerm E P k

theorem partial_sum_telescope (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) (N : ℕ) :
    E.h P + ∑ k ∈ Finset.range N, tateTerm E P k =
      E.h ((2 ^ N) • P) / (4 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      unfold tateTerm
      have hpow : (4 : ℝ) ^ (N + 1) = (4 : ℝ) ^ N * 4 := pow_succ (4 : ℝ) N
      have h4ne : (4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      rw [hpow]
      field_simp
      ring

theorem tendsto_canonicalHeight (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    Filter.Tendsto (fun N : ℕ => E.h ((2 ^ N) • P) / (4 : ℝ) ^ N)
      Filter.atTop (nhds (canonicalHeight E P)) := by
  have hsum : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, tateTerm E P k)
      Filter.atTop (nhds (∑' k : ℕ, tateTerm E P k)) :=
    (tateTerm_summable E P).hasSum.tendsto_sum_nat
  refine (hsum.const_add (E.h P)).congr (fun N => ?_)
  exact partial_sum_telescope E P N

theorem canonicalHeight_zero (E : NaiveHeightQuadEstimate W) :
    canonicalHeight E 0 = 0 := by
  have hconst : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds
  have hseq :
      (fun N : ℕ => E.h ((2 ^ N) • (0 : RationalPoints W)) / (4 : ℝ) ^ N) = fun _ => 0 := by
    funext N
    simp [nsmul_zero, E.h_zero]
  rw [← hseq] at hconst
  exact tendsto_nhds_unique (tendsto_canonicalHeight E 0) hconst

theorem canonicalHeight_nonneg (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    0 ≤ canonicalHeight E P := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_canonicalHeight E P) ?_
  exact Filter.Eventually.of_forall fun N => div_nonneg (E.h_nonneg _) (by positivity)

theorem canonicalHeight_neg (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    canonicalHeight E (-P) = canonicalHeight E P := by
  have hseq :
      (fun N : ℕ => E.h ((2 ^ N) • (-P)) / (4 : ℝ) ^ N) =
        fun N : ℕ => E.h ((2 ^ N) • P) / (4 : ℝ) ^ N := by
    funext N
    rw [nsmul_neg_pt, E.h_neg]
  have h1 := tendsto_canonicalHeight E (-P)
  rw [hseq] at h1
  exact tendsto_nhds_unique h1 (tendsto_canonicalHeight E P)

theorem canonicalHeight_two_smul (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    canonicalHeight E ((2 : ℕ) • P) = 4 * canonicalHeight E P := by
  have h1 := tendsto_canonicalHeight E ((2 : ℕ) • P)
  have h2 :
      Filter.Tendsto (fun N : ℕ => 4 * (E.h ((2 ^ (N + 1)) • P) / (4 : ℝ) ^ (N + 1)))
        Filter.atTop (nhds (4 * canonicalHeight E P)) :=
    ((tendsto_canonicalHeight E P).comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
  have h2' :
      Filter.Tendsto (fun N : ℕ => E.h ((2 ^ N) • ((2 : ℕ) • P)) / (4 : ℝ) ^ N)
        Filter.atTop (nhds (4 * canonicalHeight E P)) := by
    refine h2.congr (fun N => ?_)
    have hsm : (2 ^ (N + 1)) • P = (2 ^ N) • ((2 : ℕ) • P) := by
      rw [pow_succ, mul_comm, mul_nsmul]
    have hpow : (4 : ℝ) ^ (N + 1) = 4 * (4 : ℝ) ^ N := by
      rw [pow_succ, mul_comm]
    have h4ne : (4 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [hsm, hpow]
    field_simp
  exact tendsto_nhds_unique h1 h2'

theorem canonicalHeight_pow_two_smul (E : NaiveHeightQuadEstimate W)
    (k : ℕ) (P : RationalPoints W) :
    canonicalHeight E ((2 ^ k) • P) = (4 : ℝ) ^ k * canonicalHeight E P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_nsmul, canonicalHeight_two_smul, ih]
      ring

theorem canonicalHeight_parallelogram (E : NaiveHeightQuadEstimate W)
    (P Q : RationalPoints W) :
    canonicalHeight E (P + Q) + canonicalHeight E (P - Q) =
      2 * canonicalHeight E P + 2 * canonicalHeight E Q := by
  have hLHS := (tendsto_canonicalHeight E (P + Q)).add (tendsto_canonicalHeight E (P - Q))
  have hRHS :=
    ((tendsto_canonicalHeight E P).const_mul 2).add ((tendsto_canonicalHeight E Q).const_mul 2)
  let d : ℕ → ℝ := fun N =>
    (E.h ((2 ^ N) • (P + Q)) / (4 : ℝ) ^ N + E.h ((2 ^ N) • (P - Q)) / (4 : ℝ) ^ N) -
      (2 * (E.h ((2 ^ N) • P) / (4 : ℝ) ^ N) + 2 * (E.h ((2 ^ N) • Q) / (4 : ℝ) ^ N))
  have hGeomZero :
      Filter.Tendsto (fun N : ℕ => E.parallelogramBound * ((1 / 4 : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
    have h14 := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tendsto_atTop_zero
    simpa using h14.const_mul E.parallelogramBound
  have hNegGeomZero :
      Filter.Tendsto (fun N : ℕ => -(E.parallelogramBound * ((1 / 4 : ℝ) ^ N)))
        Filter.atTop (nhds 0) := by
    simpa using hGeomZero.neg
  have hBound : ∀ N : ℕ, |d N| ≤ E.parallelogramBound * ((1 / 4 : ℝ) ^ N) := by
    intro N
    have hlin1 : (2 ^ N) • (P + Q) = (2 ^ N) • P + (2 ^ N) • Q := smul_add _ _ _
    have hlin2 : (2 ^ N) • (P - Q) = (2 ^ N) • P - (2 ^ N) • Q := smul_sub _ _ _
    have hpar := E.parallelogram_diff ((2 ^ N) • P) ((2 ^ N) • Q)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
    have h4ne : (4 : ℝ) ^ N ≠ 0 := h4pos.ne'
    dsimp only [d]
    rw [hlin1, hlin2]
    calc
      |(E.h ((2 ^ N) • P + (2 ^ N) • Q) / (4 : ℝ) ^ N +
          E.h ((2 ^ N) • P - (2 ^ N) • Q) / (4 : ℝ) ^ N) -
        (2 * (E.h ((2 ^ N) • P) / (4 : ℝ) ^ N) + 2 * (E.h ((2 ^ N) • Q) / (4 : ℝ) ^ N))|
          = |(E.h ((2 ^ N) • P + (2 ^ N) • Q) + E.h ((2 ^ N) • P - (2 ^ N) • Q) -
              2 * E.h ((2 ^ N) • P) - 2 * E.h ((2 ^ N) • Q)) / (4 : ℝ) ^ N| := by
                congr 1
                field_simp
                ring
      _ = |E.h ((2 ^ N) • P + (2 ^ N) • Q) + E.h ((2 ^ N) • P - (2 ^ N) • Q) -
              2 * E.h ((2 ^ N) • P) - 2 * E.h ((2 ^ N) • Q)| / (4 : ℝ) ^ N := by
                rw [abs_div, abs_of_pos h4pos]
      _ ≤ E.parallelogramBound / (4 : ℝ) ^ N := div_le_div_of_nonneg_right hpar h4pos.le
      _ = E.parallelogramBound * ((1 / 4 : ℝ) ^ N) := by
            rw [one_div, inv_pow, div_eq_mul_inv]
  have hdZero : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hNegGeomZero hGeomZero
      (fun N => (abs_le.mp (hBound N)).1)
      (fun N => (abs_le.mp (hBound N)).2)
  have hDiffEq := tendsto_nhds_unique (hLHS.sub hRHS) hdZero
  linarith

/-- Bilinear Néron–Tate height pairing `⟨P, Q⟩ = ½ (ĥ(P + Q) - ĥ(P) - ĥ(Q))`. -/
noncomputable def ntPairing (E : NaiveHeightQuadEstimate W)
    (P Q : RationalPoints W) : ℝ :=
  (canonicalHeight E (P + Q) - canonicalHeight E P - canonicalHeight E Q) / 2

theorem ntPairing_symm (E : NaiveHeightQuadEstimate W) (P Q : RationalPoints W) :
    ntPairing E P Q = ntPairing E Q P := by
  unfold ntPairing
  rw [add_comm P Q]
  ring

theorem ntPairing_zero_left (E : NaiveHeightQuadEstimate W) (Q : RationalPoints W) :
    ntPairing E 0 Q = 0 := by
  unfold ntPairing
  rw [zero_add, canonicalHeight_zero]
  ring

theorem ntPairing_self (E : NaiveHeightQuadEstimate W) (P : RationalPoints W) :
    ntPairing E P P = canonicalHeight E P := by
  unfold ntPairing
  rw [← two_nsmul, canonicalHeight_two_smul]
  ring

theorem ntPairing_add_left (E : NaiveHeightQuadEstimate W) (P Q R : RationalPoints W) :
    ntPairing E (P + Q) R = ntPairing E P R + ntPairing E Q R := by
  have h1 := canonicalHeight_parallelogram E (P + R) Q
  have h2 := canonicalHeight_parallelogram E P (Q - R)
  have h4 := canonicalHeight_parallelogram E Q R
  have h5 := canonicalHeight_parallelogram E (P + Q) R
  rw [show (P + R) + Q = P + Q + R by abel,
      show (P + R) - Q = P - Q + R by abel] at h1
  rw [show P + (Q - R) = P + Q - R by abel,
      show P - (Q - R) = P - Q + R by abel] at h2
  rw [show (P + Q) + R = P + Q + R by abel,
      show (P + Q) - R = P + Q - R by abel] at h5
  unfold ntPairing
  linarith

theorem ntPairing_neg_left (E : NaiveHeightQuadEstimate W) (P Q : RationalPoints W) :
    ntPairing E (-P) Q = -ntPairing E P Q := by
  have h := ntPairing_add_left E (-P) P Q
  rw [neg_add_cancel, ntPairing_zero_left] at h
  linarith

theorem ntPairing_nsmul_left (E : NaiveHeightQuadEstimate W)
    (n : ℕ) (P Q : RationalPoints W) :
    ntPairing E (n • P) Q = (n : ℝ) * ntPairing E P Q := by
  induction n with
  | zero => simp [ntPairing_zero_left]
  | succ n ih =>
      rw [succ_nsmul, ntPairing_add_left, ih]
      push_cast
      ring

theorem ntPairing_torsion_left (E : NaiveHeightQuadEstimate W)
    (P : RationalPoints W) (hP : P ∈ ellipticTorsionSubgroup W) (Q : RationalPoints W) :
    ntPairing E P Q = 0 := by
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hP with
    ⟨m, hm, hmP⟩
  have hmul : (m : ℝ) * ntPairing E P Q = 0 := by
    rw [← ntPairing_nsmul_left, hmP, ntPairing_zero_left]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hmul).resolve_left hmne

theorem canonicalHeight_torsion (E : NaiveHeightQuadEstimate W)
    (P : RationalPoints W) (hP : P ∈ ellipticTorsionSubgroup W) :
    canonicalHeight E P = 0 := by
  rw [← ntPairing_self E P]
  exact ntPairing_torsion_left E P hP P

/-- Construct `NeronTateHeightData W r` directly from canonical height `E` and generators. -/
noncomputable def toNeronTateHeightData (E : NaiveHeightQuadEstimate W) {r : ℕ}
    (freeBasis : Fin r → RationalPoints W)
    (basis_generates_quotient :
      ∀ P : RationalPoints W,
        ∃ c : Fin r → ℤ,
          P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W)
    (gram_posDef :
      (Matrix.of fun i j => ntPairing E (freeBasis i) (freeBasis j)).PosDef) :
    NeronTateHeightData W r where
  pairing := ntPairing E
  pairing_symm := ntPairing_symm E
  pairing_add_left := ntPairing_add_left E
  pairing_neg_left := ntPairing_neg_left E
  torsion_left_zero := ntPairing_torsion_left E
  freeBasis := freeBasis
  basis_generates_quotient := basis_generates_quotient
  gram_posDef := gram_posDef

end NaiveHeightQuadEstimate

/-! ## Section 2: Unconditional Rank-0 Constructor & Curve `11a1` Testbed -/

/-- Any `0 × 0` real matrix is vacuously positive definite. -/
theorem rankZeroGram_posDef (H : Matrix (Fin 0) (Fin 0) ℝ) : H.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext i
    exact Fin.elim0 i
  · intro x hx
    exact False.elim (hx (Subsingleton.elim x 0))

/-- Unconditional `NeronTateHeightData W 0` whenever `E(ℚ)` is pure torsion (`rank = 0`). -/
noncomputable def rankZeroNeronTateHeightData
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hTors : ∀ P : RationalPoints W, P ∈ ellipticTorsionSubgroup W) :
    NeronTateHeightData W 0 where
  pairing _ _ := 0
  pairing_symm _ _ := rfl
  pairing_add_left _ _ _ := by ring
  pairing_neg_left _ _ := by ring
  torsion_left_zero _ _ _ := rfl
  freeBasis := Fin.elim0
  basis_generates_quotient P := ⟨Fin.elim0, by simpa [sub_zero] using hTors P⟩
  gram_posDef := rankZeroGram_posDef _

/-- Integral minimal model of elliptic curve `11a1`: `Y² + Y = X³ - X²`. -/
def W11a1_int : WeierstrassCurve ℤ :=
  ⟨0, -1, 1, 0, 0⟩

/-- Rational Weierstrass curve `11a1`: `Y² + Y = X³ - X²`. -/
def W11a1 : WeierstrassCurve ℚ :=
  ⟨0, -1, 1, 0, 0⟩

theorem W11a1_eq_map : W11a1 = W11a1_int.map (Int.castRingHom ℚ) := by
  ext <;> simp [W11a1, W11a1_int, WeierstrassCurve.map]

theorem W11a1_int_Δ : W11a1_int.Δ = -11 := by
  decide

theorem W11a1_Δ : W11a1.Δ = -11 := by
  rw [W11a1_eq_map, WeierstrassCurve.map_Δ, W11a1_int_Δ]
  norm_num

instance W11a1_isElliptic : W11a1.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, W11a1_Δ]
  exact isUnit_iff_exists_inv.mpr ⟨-1 / 11, by norm_num⟩

theorem W11a1_badPrimes : W11a1_int.Δ.natAbs.primeFactors = {11} := by
  rw [W11a1_int_Δ]
  have h11 : Nat.Prime 11 := by norm_num
  simpa using h11.primeFactors

/-- The four explicit affine rational torsion points on `11a1`. -/
def P11a1_0_0 : RationalPoints W11a1 :=
  .some (x := 0) (y := 0) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [W11a1])

def P11a1_0_neg1 : RationalPoints W11a1 :=
  .some (x := 0) (y := -1) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [W11a1])

def P11a1_1_0 : RationalPoints W11a1 :=
  .some (x := 1) (y := 0) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [W11a1])

def P11a1_1_neg1 : RationalPoints W11a1 :=
  .some (x := 1) (y := -1) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [W11a1])

theorem P11a1_0_0_ne_zero : P11a1_0_0 ≠ 0 := by
  intro h
  cases h

theorem P11a1_0_0_ne_0_neg1 : P11a1_0_0 ≠ P11a1_0_neg1 := by
  intro h
  first
  | (simp [P11a1_0_0, P11a1_0_neg1] at h; done)
  | (simp [P11a1_0_0, P11a1_0_neg1] at h; norm_num at h)

theorem P11a1_0_0_ne_1_0 : P11a1_0_0 ≠ P11a1_1_0 := by
  intro h
  first
  | (simp [P11a1_0_0, P11a1_1_0] at h; done)
  | (simp [P11a1_0_0, P11a1_1_0] at h; norm_num at h)

theorem P11a1_1_0_ne_1_neg1 : P11a1_1_0 ≠ P11a1_1_neg1 := by
  intro h
  first
  | (simp [P11a1_1_0, P11a1_1_neg1] at h; done)
  | (simp [P11a1_1_0, P11a1_1_neg1] at h; norm_num at h)

/-! ## Section 3: Concrete 2-Descent & `KummerSelmerShaAtLevel` Rank Bound -/

/-- The 2-descent quotient `E(ℚ) / 2 E(ℚ)`. -/
abbrev twoDescentQuotient (W : WeierstrassCurve ℚ) [W.IsElliptic] : Type :=
  E_mod_pn W 2 1

/-- Concrete 2-Selmer descent package binding `E(ℚ)/2E(ℚ)` to `localSelmerSubgroup`
and the 2-torsion of `Sha(E/ℚ)`. -/
structure TwoSelmerDescentPackage (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  Place : Type 0
  Cohomology : Type 0
  LocalCohomology : Place → Type 0
  [cohomology_addCommGroup : AddCommGroup Cohomology]
  [localCohomology_addCommGroup : ∀ v, AddCommGroup (LocalCohomology v)]
  localMap : (v : Place) → Cohomology →+ LocalCohomology v
  kummerImage : (v : Place) → AddSubgroup (LocalCohomology v)
  Sha : Type 0
  [sha_addCommGroup : AddCommGroup Sha]
  exactSeq :
    KummerSelmerShaAtLevel W (localSelmerSubgroup localMap kummerImage) Sha 2 1

attribute [instance] TwoSelmerDescentPackage.cohomology_addCommGroup
attribute [instance] TwoSelmerDescentPackage.localCohomology_addCommGroup
attribute [instance] TwoSelmerDescentPackage.sha_addCommGroup

namespace TwoSelmerDescentPackage

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

def selmer2 (pkg : TwoSelmerDescentPackage W) : Type 0 :=
  localSelmerSubgroup pkg.localMap pkg.kummerImage

theorem twoSelmer_card_formula (pkg : TwoSelmerDescentPackage W) :
    Nat.card (localSelmerSubgroup pkg.localMap pkg.kummerImage) =
      Nat.card (E_mod_pn W 2 1) * Nat.card (torsionByNatSubgroup pkg.Sha 2) :=
  pkg.exactSeq.cardinality_identity

/-- Exact 2-adic descent rank equation from Mordell–Weil splitting
`E(ℚ)/2E(ℚ) ≃ (Fin r → ZMod 2) × T_mod_2`. -/
theorem twoSelmer_rank_balance_eq
    (pkg : TwoSelmerDescentPackage W)
    {r dimT2 dimSha2 dimSel2 : ℕ}
    (T_mod_2 : Type 0)
    (hMW : E_mod_pn W 2 1 ≃ FreeMordellWeilLevel 2 1 r × T_mod_2)
    (hT2 : Nat.card T_mod_2 = 2 ^ dimT2)
    (hSha2 : Nat.card (torsionByNatSubgroup pkg.Sha 2) = 2 ^ dimSha2)
    (hSel2 : Nat.card (localSelmerSubgroup pkg.localMap pkg.kummerImage) = 2 ^ dimSel2) :
    r + dimT2 + dimSha2 = dimSel2 := by
  have hCard := pkg.twoSelmer_card_formula
  have hFree : Nat.card (FreeMordellWeilLevel 2 1 r) = 2 ^ r := by
    simpa [one_mul] using freeMordellWeilLevel_card 2 1 r (by decide)
  have hMWCard : Nat.card (E_mod_pn W 2 1) = 2 ^ r * 2 ^ dimT2 := by
    rw [Nat.card_congr hMW, Nat.card_prod, hFree, hT2]
  rw [hSel2, hMWCard, hSha2] at hCard
  have hPow : 2 ^ dimSel2 = 2 ^ (r + dimT2 + dimSha2) := by
    rw [hCard, ← pow_add, ← pow_add]
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hPow).symm

/-- Rank upper bound from 2-descent: `rank + dim_2(E[2]) ≤ dim_2(Sel_2)`. -/
theorem twoSelmer_rank_le_selmer_sub_torsion
    (pkg : TwoSelmerDescentPackage W)
    {r dimT2 dimSha2 dimSel2 : ℕ}
    (T_mod_2 : Type 0)
    (hMW : E_mod_pn W 2 1 ≃ FreeMordellWeilLevel 2 1 r × T_mod_2)
    (hT2 : Nat.card T_mod_2 = 2 ^ dimT2)
    (hSha2 : Nat.card (torsionByNatSubgroup pkg.Sha 2) = 2 ^ dimSha2)
    (hSel2 : Nat.card (localSelmerSubgroup pkg.localMap pkg.kummerImage) = 2 ^ dimSel2) :
    r + dimT2 ≤ dimSel2 := by
  have hEq := pkg.twoSelmer_rank_balance_eq T_mod_2 hMW hT2 hSha2 hSel2
  omega

end TwoSelmerDescentPackage

end Imscribing.Millennium.TrilatticeBSD
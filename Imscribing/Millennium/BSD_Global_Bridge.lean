import Mathlib
import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.BSD_W11a1_Descent
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSDArithmeticGeometry

noncomputable section

namespace Imscribing.Millennium.BSDGlobalBridge

open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution
open Imscribing.Millennium.TrilatticeBSD.LeadingTerm
open Imscribing.Millennium.BSDResolution

/-- Any curve whose rational points are all torsion has `Millennium.BSD.ellipticRank W = 0`. -/
theorem bsd_all_torsion_implies_ellipticRank_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hTors : ∀ P : RationalPoints W, P ∈ ellipticTorsionSubgroup W) :
    Millennium.BSD.ellipticRank W = 0 :=
  bsd_ellipticRank_eq_of_neronTateHeightData W (rankZeroNeronTateHeightData W hTors)

/-- Any `2`-divisible curve `W / ℚ` has `Millennium.BSD.ellipticRank W = 0`. -/
theorem bsd_two_divisible_implies_ellipticRank_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hDiv : ∀ P : RationalPoints W, ∃ Q : RationalPoints W, (2 : ℕ) • Q = P) :
    Millennium.BSD.ellipticRank W = 0 :=
  bsd_all_torsion_implies_ellipticRank_zero W (two_divisible_forces_all_torsion W hDiv)

/-- Strong Mordell–Weil theorem discharged for any curve with finite `E(ℚ)/2E(ℚ)`. -/
theorem bsd_mordellWeil_of_weak
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1)) :
    AddGroup.FG (Millennium.BSD.MordellWeilGroup W) :=
  mordellWeil_fg_of_weak W hWeak

/-- Unconditional existence of `GlobalMinimalModel W` and matching `HasseWeilDirichletData`
for every elliptic curve `W : WeierstrassCurve ℚ`. -/
def universalMinimalDirichlet
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Σ m : GlobalMinimalModel W, HasseWeilDirichletData W m :=
  let m := Classical.choice (exists_globalMinimalModel W)
  ⟨m, unconditionalHasseWeilDirichlet W m⟩

/-- `BSDReentrantConjecture` directly implies `Millennium.BSD.BSDRankConjecture`. -/
theorem bsd_rank_conjecture_of_reentrant
    (h : BSDReentrantConjecture) :
    Millennium.BSD.BSDRankConjecture := by
  intro W _
  obtain ⟨d⟩ := h W
  exact d.rank_identity

/-- Universal geometric re-entry data imply `Millennium.BSD.BSDFullConjecture`
(both `ellipticRank W = analyticRank W` and `Finite (TateShafarevich W)`). -/
theorem bsd_full_conjecture_of_geometric
    (h : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      ∃ (Place : Type 0) (Global : Type 0) (Local : Place → Type 0) (Coeff : Type 0)
        (_ : AddCommGroup Global) (_ : ∀ v, AddCommGroup (Local v)) (_ : AddCommGroup Coeff),
        Nonempty (BSDGeometricReentrantData W Place Global Local Coeff)) :
    Millennium.BSD.BSDFullConjecture := by
  intro W _
  obtain ⟨Place, Global, Local, Coeff, _, _, _, ⟨D⟩⟩ := h W
  exact ⟨D.bsdRankCertificate, D.tateShafarevich_finite⟩

/-- Unconditional master BSD closure + `ellipticRank W = r = analyticOrderAtOne`
from any `PrimePowerSelmerTower W p r`, free basis, and leading-term normal form. -/
theorem bsd_global_closure_of_tower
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
             torsionFinite := ellipticTorsionSubgroup_finite W
             selmerData := T.toSelmerCorankBalance
             sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume) :
    let c := unconditionalBSDResolutionClosure_of_tower W T freeBasis basis_generates_quotient
      gram_posDef periodData shaData tamagawaData (ellipticTorsionSubgroup_finite W)
      L leadingCoeff normalForm hLeading
    Millennium.BSD.ellipticRank W = r ∧
    Millennium.BSD.ellipticRank W = c.analyticOrderAtOne ∧
    c.witness.leadingCoeff =
      Complex.ofReal c.witness.invariants.toBSDArithmeticFactors.arithmeticVolume := by
  dsimp only
  let c := unconditionalBSDResolutionClosure_of_tower W T freeBasis basis_generates_quotient
    gram_posDef periodData shaData tamagawaData (ellipticTorsionSubgroup_finite W)
    L leadingCoeff normalForm hLeading
  refine ⟨?_, bsd_ellipticRank_eq_analyticOrderAtOne W c, bsd_leading_coefficient_identity W c⟩
  exact bsd_ellipticRank_eq_of_neronTateHeightData W
    (unconditionalNeronTateHeightData W freeBasis basis_generates_quotient gram_posDef)

private theorem unconditionalCanonicalHeight_pow_two_smul
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : RationalPoints W) (k : ℕ) :
    unconditionalCanonicalHeight W ((2 ^ k) • P) =
      (4 ^ k : ℝ) * unconditionalCanonicalHeight W P := by
  dsimp only [unconditionalCanonicalHeight]
  let E := unconditionalNaiveHeightEstimate W
  induction k with
  | zero => simp
  | succ k ih =>
      have h2k : (2 ^ (k + 1)) • P = (2 : ℕ) • ((2 ^ k) • P) := by
        rw [pow_succ', two_mul, add_nsmul, two_nsmul]
      rw [h2k, E.canonicalHeight_two_smul, ih, pow_succ']
      ring

/-- Exact kernel characterization: `ĥ(P) = 0 ↔ P ∈ E(ℚ)_tors` for every `W / ℚ`. -/
theorem unconditionalCanonicalHeight_eq_zero_iff_torsion
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (P : RationalPoints W) :
    unconditionalCanonicalHeight W P = 0 ↔ P ∈ ellipticTorsionSubgroup W := by
  constructor
  · intro h0
    have hfin := unconditionalCanonicalHeight_northcott W 0
    let S := {Q : RationalPoints W | unconditionalCanonicalHeight W Q ≤ 0}
    letI : Finite S := hfin.to_subtype
    have hmem : ∀ k : ℕ, (2 ^ k) • P ∈ S := fun k => by
      change unconditionalCanonicalHeight W ((2 ^ k) • P) ≤ 0
      rw [unconditionalCanonicalHeight_pow_two_smul, h0, mul_zero]
    obtain ⟨j, k, hne, hjk⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨(2 ^ k) • P, hmem k⟩ : S))
    have hEq : (2 ^ j) • P = (2 ^ k) • P := congrArg Subtype.val hjk
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
      have hm_pos : 0 < 2 ^ k - 2 ^ j := Nat.sub_pos_of_lt hpow
      have hm_zero : (2 ^ k - 2 ^ j) • P = 0 := by
        apply add_right_cancel (b := (2 ^ j) • P)
        rw [← add_nsmul, Nat.sub_add_cancel hpow.le, zero_add, hEq]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ k - 2 ^ j, hm_pos, hm_zero⟩
    · have hpow : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
      have hm_pos : 0 < 2 ^ j - 2 ^ k := Nat.sub_pos_of_lt hpow
      have hm_zero : (2 ^ j - 2 ^ k) • P = 0 := by
        apply add_right_cancel (b := (2 ^ k) • P)
        rw [← add_nsmul, Nat.sub_add_cancel hpow.le, zero_add, hEq]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ j - 2 ^ k, hm_pos, hm_zero⟩
  · exact unconditionalCanonicalHeight_torsion W P

/-- Northcott positive minimum gap: there exists `δ > 0` below `ĥ(Q)` for all non-torsion `Q`. -/
theorem unconditionalCanonicalHeight_pos_min
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Q : RationalPoints W, Q ∉ ellipticTorsionSubgroup W →
        δ ≤ unconditionalCanonicalHeight W Q := by
  have hfin : {Q : RationalPoints W | unconditionalCanonicalHeight W Q ≤ 1}.Finite :=
    unconditionalCanonicalHeight_northcott W 1
  have hsub : {Q : RationalPoints W |
      unconditionalCanonicalHeight W Q ≤ 1 ∧ Q ∉ ellipticTorsionSubgroup W}.Finite :=
    hfin.subset fun _ h => h.1
  let F : Finset (RationalPoints W) := hsub.toFinset
  by_cases hF : F.Nonempty
  · refine ⟨min 1 (F.inf' hF (unconditionalCanonicalHeight W)), ?_, ?_⟩
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hF).mpr fun Q hQ => ?_)
      have hmem : unconditionalCanonicalHeight W Q ≤ 1 ∧ Q ∉ ellipticTorsionSubgroup W := by
        simpa [F] using hQ
      have hnn := (unconditionalNaiveHeightEstimate W).canonicalHeight_nonneg Q
      refine lt_of_le_of_ne hnn ?_
      intro h0
      exact hmem.2 ((unconditionalCanonicalHeight_eq_zero_iff_torsion W Q).mp h0.symm)
    · intro Q hQ
      by_cases hle : unconditionalCanonicalHeight W Q ≤ 1
      · have hQF : Q ∈ F := by simpa [F] using ⟨hle, hQ⟩
        exact (min_le_right _ _).trans (Finset.inf'_le _ hQF)
      · exact (min_le_left _ _).trans (le_of_not_ge hle)
  · refine ⟨1, zero_lt_one, fun Q hQ => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact hF ⟨Q, by simpa [F] using ⟨hlt.le, hQ⟩⟩

private theorem ntPairing_nsmul_left
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ℕ) (P Q : RationalPoints W) :
    unconditionalNTPairing W (n • P) Q = (n : ℝ) * unconditionalNTPairing W P Q := by
  induction n with
  | zero =>
      simp only [zero_nsmul, Nat.cast_zero, zero_mul]
      simpa [unconditionalNTPairing] using (unconditionalNaiveHeightEstimate W).ntPairing_zero_left Q
  | succ n ih =>
      rw [add_nsmul, one_nsmul, unconditionalNTPairing_add_left, ih]
      push_cast; ring

private theorem ntPairing_zsmul_left
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : ℤ) (P Q : RationalPoints W) :
    unconditionalNTPairing W (c • P) Q = (c : ℝ) * unconditionalNTPairing W P Q := by
  cases c with
  | ofNat n =>
      simpa using ntPairing_nsmul_left W n P Q
  | negSucc n =>
      rw [Int.negSucc_eq, neg_zsmul, unconditionalNTPairing_neg_left,
        show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        natCast_zsmul, ntPairing_nsmul_left]
      push_cast; ring

private theorem ntPairing_sum_left
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (c : Fin r → ℤ) (B : Fin r → RationalPoints W) (Q : RationalPoints W) :
    unconditionalNTPairing W (∑ i : Fin r, c i • B i) Q =
      ∑ i : Fin r, (c i : ℝ) * unconditionalNTPairing W (B i) Q := by
  classical
  have hgen : ∀ s : Finset (Fin r),
      unconditionalNTPairing W (∑ i ∈ s, c i • B i) Q =
        ∑ i ∈ s, (c i : ℝ) * unconditionalNTPairing W (B i) Q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        simpa [unconditionalNTPairing] using
          (unconditionalNaiveHeightEstimate W).ntPairing_zero_left Q
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, unconditionalNTPairing_add_left, ntPairing_zsmul_left,
          ih, Finset.sum_insert hi]
  exact hgen Finset.univ

private theorem canonicalHeight_sum_eq_gram
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (c : Fin r → ℤ) (B : Fin r → RationalPoints W) :
    unconditionalCanonicalHeight W (∑ i : Fin r, c i • B i) =
      (fun i => (c i : ℝ)) ⬝ᵥ
        (Matrix.of fun i j => unconditionalNTPairing W (B i) (B j)).mulVec
          (fun i => (c i : ℝ)) := by
  let G := Matrix.of fun i j => unconditionalNTPairing W (B i) (B j)
  calc
    unconditionalCanonicalHeight W (∑ i : Fin r, c i • B i)
        = unconditionalNTPairing W (∑ i : Fin r, c i • B i) (∑ j : Fin r, c j • B j) :=
          ((unconditionalNaiveHeightEstimate W).ntPairing_self _).symm
    _ = ∑ i : Fin r, (c i : ℝ) *
          unconditionalNTPairing W (B i) (∑ j : Fin r, c j • B j) := ntPairing_sum_left W c B _
    _ = ∑ i : Fin r, (c i : ℝ) *
          (∑ j : Fin r, (c j : ℝ) * unconditionalNTPairing W (B j) (B i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [unconditionalNTPairing_symm, ntPairing_sum_left]
    _ = (fun i => (c i : ℝ)) ⬝ᵥ G.mulVec (fun i => (c i : ℝ)) := by
          simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [unconditionalNTPairing_symm W (B j) (B i)]
          ring

/-- Any `ℤ`-linearly independent set modulo torsion has `PosDef` Néron–Tate Gram matrix over `ℝ`. -/
theorem unconditionalNTPairing_gram_posDef
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (freeBasis : Fin r → RationalPoints W)
    (hLinIndep :
      ∀ c : Fin r → ℤ,
        (∑ i : Fin r, c i • freeBasis i) ∈ ellipticTorsionSubgroup W → c = 0) :
    (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef := by
  let G : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j => unconditionalNTPairing W (freeBasis i) (freeBasis j)
  have hHerm : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact unconditionalNTPairing_symm W (freeBasis j) (freeBasis i)
  cases r with
  | zero =>
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨hHerm, fun v hv => (hv (funext fun i => i.elim0)).elim⟩
  | succ r' =>
      let n : ℕ := r' + 1
      have hsym : ∀ a b : Fin n → ℝ, a ⬝ᵥ G.mulVec b = b ⬝ᵥ G.mulVec a := by
        intro a b
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hGij : G j i = G i j := by
          dsimp [G]
          exact unconditionalNTPairing_symm W (freeBasis j) (freeBasis i)
        rw [hGij]; ring
      have quad_expand : ∀ (a b : Fin n → ℝ) (c : ℝ),
          (a + c • b) ⬝ᵥ G.mulVec (a + c • b) =
            a ⬝ᵥ G.mulVec a + 2 * c * (b ⬝ᵥ G.mulVec a) + c ^ 2 * (b ⬝ᵥ G.mulVec b) := by
        intro a b c
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsym a b]
        simp only [smul_eq_mul]
        ring
      have hPSD : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ G.mulVec x := by
        intro x
        let q : ℕ → Fin n → ℝ := fun k i => (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) / ((k + 1 : ℕ) : ℝ)
        have hq_nonneg : ∀ k : ℕ, 0 ≤ q k ⬝ᵥ G.mulVec (q k) := by
          intro k
          let c : Fin n → ℤ := fun i => ⌊((k + 1 : ℕ) : ℝ) * x i⌋
          have hscale : q k = (((k + 1 : ℕ) : ℝ)⁻¹) • (fun i => (c i : ℝ)) := by
            ext i
            change (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) / ((k + 1 : ℕ) : ℝ) =
              (((k + 1 : ℕ) : ℝ)⁻¹) * (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ)
            ring
          have hquad : q k ⬝ᵥ G.mulVec (q k) =
              (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
                ((fun i => (c i : ℝ)) ⬝ᵥ G.mulVec (fun i => (c i : ℝ))) := by
            rw [hscale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]
            ring
          rw [hquad, ← canonicalHeight_sum_eq_gram W c freeBasis]
          exact mul_nonneg (sq_nonneg _)
            ((unconditionalNaiveHeightEstimate W).canonicalHeight_nonneg _)
        have hq_tend : ∀ i : Fin n, Filter.Tendsto (fun k => q k i) Filter.atTop (nhds (x i)) := by
          intro i
          refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
            ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (Filter.tendsto_add_atTop_nat 1))
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have h1 : (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * x i :=
            Int.floor_le _
          have h2 : ((k + 1 : ℕ) : ℝ) * x i - 1 < (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * x i)]
          rw [Real.norm_eq_abs, abs_le]
          dsimp [q]
          constructor
          · have hle : (((k + 1 : ℕ) : ℝ) * x i - 1) / ((k + 1 : ℕ) : ℝ) ≤
                (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h2.le hk_pos.le
            have hEq : (((k + 1 : ℕ) : ℝ) * x i - 1) / ((k + 1 : ℕ) : ℝ) =
                x i - 1 / ((k + 1 : ℕ) : ℝ) := by
              field_simp [hk_pos.ne']
            linarith
          · have hle : (⌊((k + 1 : ℕ) : ℝ) * x i⌋ : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
                (((k + 1 : ℕ) : ℝ) * x i) / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h1 hk_pos.le
            have hEq : (((k + 1 : ℕ) : ℝ) * x i) / ((k + 1 : ℕ) : ℝ) = x i := by
              field_simp [hk_pos.ne']
            linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
        have hCont : Continuous (fun y : Fin n → ℝ => y ⬝ᵥ G.mulVec y) := by
          simp only [dotProduct, Matrix.mulVec]
          continuity
        have hTend : Filter.Tendsto (fun k => q k ⬝ᵥ G.mulVec (q k)) Filter.atTop
            (nhds (x ⬝ᵥ G.mulVec x)) :=
          hCont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hq_tend)
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hTend
          (Filter.Eventually.of_forall hq_nonneg)
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v hv => ?_⟩
      simp only [star_trivial]
      rcases lt_or_eq_of_le (hPSD v) with hpos | hzero
      · exact hpos
      · exfalso
        have hGv : ∀ w : Fin n → ℝ, w ⬝ᵥ G.mulVec v = 0 := by
          intro w
          have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ G.mulVec v) + t ^ 2 * (w ⬝ᵥ G.mulVec w) := by
            intro t
            have h := hPSD (v + t • w)
            rw [quad_expand v w t, ← hzero, zero_add] at h
            exact h
          by_contra hw
          let t : ℝ := -(w ⬝ᵥ G.mulVec v) / ((w ⬝ᵥ G.mulVec w) + 1)
          have hden : 0 < (w ⬝ᵥ G.mulVec w) + 1 := by linarith [hPSD w]
          have ht := hquad t
          have hcalc : 2 * t * (w ⬝ᵥ G.mulVec v) + t ^ 2 * (w ⬝ᵥ G.mulVec w) =
              -((w ⬝ᵥ G.mulVec v) ^ 2) * ((w ⬝ᵥ G.mulVec w) + 2) / ((w ⬝ᵥ G.mulVec w) + 1) ^ 2 := by
            dsimp [t]; field_simp [hden.ne']; ring
          rw [hcalc] at ht
          have hnum : 0 < (w ⬝ᵥ G.mulVec v) ^ 2 * ((w ⬝ᵥ G.mulVec w) + 2) :=
            mul_pos (sq_pos_of_ne_zero hw) (by linarith [hPSD w])
          have hneg : -((w ⬝ᵥ G.mulVec v) ^ 2) * ((w ⬝ᵥ G.mulVec w) + 2) /
              ((w ⬝ᵥ G.mulVec w) + 1) ^ 2 < 0 := by
            rw [div_lt_iff₀ (pow_pos hden 2), zero_mul]
            linarith
          linarith
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
          by_contra h
          push_neg at h
          exact hv (funext h)
        obtain ⟨δ, hδ_pos, hδ⟩ := unconditionalCanonicalHeight_pos_min W
        let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |G i j|
        obtain ⟨M, hM₁, hM₂⟩ : ∃ M : ℕ, 1 / |v i₀| < (M : ℝ) ∧ C < δ * (M : ℝ) ^ 2 := by
          obtain ⟨M₁, hM₁'⟩ := exists_nat_gt (1 / |v i₀|)
          obtain ⟨M₂, hM₂'⟩ := exists_nat_gt (C / δ + 1)
          refine ⟨max M₁ M₂ + 1, ?_, ?_⟩
          · exact hM₁'.trans_le (by exact_mod_cast (le_max_left M₁ M₂).trans (Nat.le_succ _))
          · have hM2_le : (M₂ : ℝ) ≤ ((max M₁ M₂ + 1 : ℕ) : ℝ) := by
              exact_mod_cast (le_max_right M₁ M₂).trans (Nat.le_succ _)
            have h1 : (1 : ℝ) ≤ ((max M₁ M₂ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
            have h2 : C / δ < ((max M₁ M₂ + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            rw [div_lt_iff₀ hδ_pos] at h2
            linarith
        have hM_pos : 0 < M := by
          have : (0 : ℝ) < 1 / |v i₀| := by positivity
          exact_mod_cast this.trans hM₁
        let box : Fin (M ^ n + 1) → Fin n → Fin M := fun k i =>
          ⟨Int.toNat ⌊(M : ℝ) * Int.fract ((k : ℝ) * v i)⌋, by
            have hfr0 : 0 ≤ Int.fract ((k : ℝ) * v i) := sub_nonneg.mpr (Int.floor_le _)
            have hfr1 : Int.fract ((k : ℝ) * v i) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
            have hm0 : (0 : ℝ) ≤ (M : ℝ) * Int.fract ((k : ℝ) * v i) :=
              mul_nonneg (Nat.cast_nonneg M) hfr0
            have hm1 : (M : ℝ) * Int.fract ((k : ℝ) * v i) < (M : ℝ) :=
              mul_lt_of_lt_one_right (by exact_mod_cast hM_pos) hfr1
            have hfl0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((k : ℝ) * v i)⌋ := Int.floor_nonneg.mpr hm0
            have hfl1 : ⌊(M : ℝ) * Int.fract ((k : ℝ) * v i)⌋ < (M : ℤ) :=
              Int.floor_lt.mpr (by exact_mod_cast hm1)
            omega⟩
        have hcard : Fintype.card (Fin n → Fin M) < Fintype.card (Fin (M ^ n + 1)) := by
          simp [Fintype.card_fun, Fintype.card_fin]
        obtain ⟨k₁, k₂, hkne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
        have run_step : ∀ a b : Fin (M ^ n + 1), a < b → box a = box b → False := by
          intro a b hab hbox_ab
          let q : ℤ := (b : ℤ) - (a : ℤ)
          have hq_pos : 1 ≤ q := by dsimp [q]; omega
          let p : Fin n → ℤ := fun i => ⌊(b : ℝ) * v i⌋ - ⌊(a : ℝ) * v i⌋
          have herr : ∀ i : Fin n, |(p i : ℝ) - (q : ℝ) * v i| ≤ 1 / (M : ℝ) := by
            intro i
            have hbi : (box a i).val = (box b i).val := congrArg Fin.val (congrFun hbox_ab i)
            dsimp [box] at hbi
            have hfl1_0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((a : ℝ) * v i)⌋ :=
              Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (Int.floor_le _)))
            have hfl2_0 : 0 ≤ ⌊(M : ℝ) * Int.fract ((b : ℝ) * v i)⌋ :=
              Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr (Int.floor_le _)))
            have hfl_eq :
                ⌊(M : ℝ) * Int.fract ((a : ℝ) * v i)⌋ =
                  ⌊(M : ℝ) * Int.fract ((b : ℝ) * v i)⌋ := by
              omega
            have hdiff_fr :
                |Int.fract ((b : ℝ) * v i) - Int.fract ((a : ℝ) * v i)| ≤ 1 / (M : ℝ) := by
              have ha1 := Int.floor_le ((M : ℝ) * Int.fract ((a : ℝ) * v i))
              have ha2 := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((a : ℝ) * v i))
              have hb1 := Int.floor_le ((M : ℝ) * Int.fract ((b : ℝ) * v i))
              have hb2 := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((b : ℝ) * v i))
              rw [hfl_eq] at ha1 ha2
              have hbound : |(M : ℝ) * (Int.fract ((b : ℝ) * v i) - Int.fract ((a : ℝ) * v i))| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              rw [abs_mul, abs_of_pos (by exact_mod_cast hM_pos : (0 : ℝ) < M)] at hbound
              rw [le_div_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < M), mul_comm]
              exact hbound
            have hfr : ∀ x : ℝ, Int.fract x = x - (⌊x⌋ : ℝ) := fun _ => rfl
            have hb_eq : ((b : ℤ) : ℝ) = (b : ℝ) := Int.cast_natCast b.val
            have ha_eq : ((a : ℤ) : ℝ) = (a : ℝ) := Int.cast_natCast a.val
            have hid : (p i : ℝ) - (q : ℝ) * v i =
                -(Int.fract ((b : ℝ) * v i) - Int.fract ((a : ℝ) * v i)) := by
              change ((⌊(b : ℝ) * v i⌋ - ⌊(a : ℝ) * v i⌋ : ℤ) : ℝ) -
                  (((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * v i =
                -(Int.fract ((b : ℝ) * v i) - Int.fract ((a : ℝ) * v i))
              rw [Int.cast_sub, Int.cast_sub, hb_eq, ha_eq, hfr, hfr]
              ring
            rw [hid, abs_neg]
            exact hdiff_fr
          have hp_ne : p ≠ 0 := by
            intro hp0
            have h0 := herr i₀
            have hp0i : p i₀ = 0 := congrFun hp0 i₀
            rw [hp0i, Int.cast_zero, zero_sub, abs_neg, abs_mul] at h0
            have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by
              rw [abs_of_pos (by exact_mod_cast hq_pos : (0 : ℝ) < q)]
              exact_mod_cast hq_pos
            have hv0 : |v i₀| ≤ |(q : ℝ)| * |v i₀| := le_mul_of_one_le_left (abs_nonneg _) hq_ge
            have : (M : ℝ) ≤ 1 / |v i₀| := by
              rw [le_div_iff₀ (abs_pos.mpr hi₀)]
              have h0' := le_trans hv0 h0
              rw [le_div_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < M)] at h0'
              linarith
            linarith
          have hQ_non_tors : (∑ i : Fin n, p i • freeBasis i) ∉ ellipticTorsionSubgroup W :=
            fun hmem => hp_ne (hLinIndep p hmem)
          have hQ_ge := hδ _ hQ_non_tors
          let dVec : Fin n → ℝ := fun i => (p i : ℝ) - (q : ℝ) * v i
          have hp_quad : (fun i => (p i : ℝ)) ⬝ᵥ G.mulVec (fun i => (p i : ℝ)) =
              dVec ⬝ᵥ G.mulVec dVec := by
            have hvd : (fun i => (p i : ℝ)) = dVec + (q : ℝ) • v := by
              ext i; dsimp [dVec]; ring
            have hzero2 : v ⬝ᵥ G.mulVec dVec = 0 := by
              rw [hsym]
              exact hGv dVec
            rw [hvd, quad_expand dVec v (q : ℝ), hzero2, ← hzero]
            ring
          have hupper : dVec ⬝ᵥ G.mulVec dVec ≤ C / (M : ℝ) ^ 2 := by
            calc
              dVec ⬝ᵥ G.mulVec dVec
                  ≤ |dVec ⬝ᵥ G.mulVec dVec| := le_abs_self _
              _ ≤ ∑ i : Fin n, ∑ j : Fin n, |dVec i * G i j * dVec j| := by
                    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    refine Finset.sum_le_sum fun j _ => le_of_eq (by ring_nf)
              _ ≤ ∑ i : Fin n, ∑ j : Fin n, |G i j| * (1 / (M : ℝ)) ^ 2 := by
                    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, abs_mul]
                    calc
                      |dVec i| * |G i j| * |dVec j|
                          = |G i j| * (|dVec i| * |dVec j|) := by ring
                      _ ≤ |G i j| * ((1 / (M : ℝ)) * (1 / (M : ℝ))) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul (herr i) (herr j) (abs_nonneg _) (by positivity)) (abs_nonneg _)
                      _ = |G i j| * (1 / (M : ℝ)) ^ 2 := by ring
              _ = C / (M : ℝ) ^ 2 := by
                    simp_rw [← Finset.sum_mul]
                    dsimp [C]
                    ring
          rw [canonicalHeight_sum_eq_gram W p freeBasis, hp_quad] at hQ_ge
          have hlt_d : C / (M : ℝ) ^ 2 < δ :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)).mpr hM₂
          linarith
        rcases lt_or_gt_of_ne hkne with hkl | hkl
        · exact run_step k₁ k₂ hkl hbox
        · exact run_step k₂ k₁ hkl hbox.symm

/-- Construct `NeronTateHeightData W (ellipticRank W)` unconditionally from `AddGroup.FG (RationalPoints W)`
(and hence from weak Mordell–Weil `Finite (E_mod_pn W 2 1)` via `mordellWeil_fg_of_weak`). -/
noncomputable def unconditionalNeronTateHeightData_of_fg
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hFG : AddGroup.FG (RationalPoints W)) :
    NeronTateHeightData W (Millennium.BSD.ellipticRank W) := by
  classical
  have hEx : Nonempty (NeronTateHeightData W (Millennium.BSD.ellipticRank W)) := by
    obtain ⟨n, ι, hFin, p, hp, e, ⟨φ⟩⟩ :=
      AddCommGroup.equiv_free_prod_directSum_zmod (RationalPoints W)
    letI : Fintype ι := Fintype.ofFinite ι
    let freeBasis_n : Fin n → RationalPoints W :=
      fun i => φ.symm (Finsupp.single i (1 : ℤ), 0)
    let M : ℕ := ∏ i : ι, p i ^ e i
    have hM_pos : 0 < M :=
      Finset.prod_pos fun i _ => pow_pos (hp i).pos (e i)
    have hTors_kill : ∀ t : DirectSum ι (fun i => ZMod (p i ^ e i)), M • t = 0 := by
      intro t
      exact DirectSum.induction_on t (nsmul_zero M)
        (fun j x => by
          rw [← map_nsmul]
          have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          have hx0 : M • x = 0 := by
            rw [nsmul_eq_mul]
            have hM0 : (M : ZMod (p j ^ e j)) = 0 :=
              (ZMod.natCast_eq_zero_iff M (p j ^ e j)).mpr hdvd
            rw [hM0, zero_mul]
          rw [hx0, map_zero])
        (fun x y ihx ihy => by rw [smul_add, ihx, ihy, add_zero])
    let fstPhi : RationalPoints W →+ (Fin n →₀ ℤ) :=
      (AddMonoidHom.fst (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
        φ.toAddMonoidHom
    let sndPhi : RationalPoints W →+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
      (AddMonoidHom.snd (Fin n →₀ ℤ) (DirectSum ι fun i => ZMod (p i ^ e i))).comp
        φ.toAddMonoidHom
    have hgen_n : ∀ P : RationalPoints W,
        ∃ c : Fin n → ℤ,
          P - ∑ i : Fin n, c i • freeBasis_n i ∈ ellipticTorsionSubgroup W := by
      intro P
      refine ⟨fun i => (φ P).1 i, ?_⟩
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM_pos, ?_⟩
      apply φ.injective
      have hf : (∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ)) = (φ P).1 := by
        ext j
        simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hDiff : φ (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (0, (φ P).2) := by
        refine Prod.ext ?_ ?_
        · change fstPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = 0
          rw [map_sub, map_sum]
          have hsum_fst :
              (∑ i : Fin n, fstPhi ((φ P).1 i • freeBasis_n i)) =
                ∑ i : Fin n, (φ P).1 i • Finsupp.single i (1 : ℤ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_zsmul]
            change ((φ P).1 i • (φ (freeBasis_n i))).1 = _
            simp [freeBasis_n, φ.apply_symm_apply]
          rw [hsum_fst, hf]
          exact sub_self (φ P).1
        · change sndPhi (P - ∑ i : Fin n, (φ P).1 i • freeBasis_n i) = (φ P).2
          rw [map_sub, map_sum]
          have hsum_snd :
              (∑ i : Fin n, sndPhi ((φ P).1 i • freeBasis_n i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [map_zsmul]
            change ((φ P).1 i • (φ (freeBasis_n i))).2 = 0
            simp [freeBasis_n, φ.apply_symm_apply]
          rw [hsum_snd, sub_zero]
          rfl
      rw [map_nsmul, hDiff, map_zero]
      refine Prod.ext ?_ ?_
      · change M • (0 : Fin n →₀ ℤ) = 0
        exact smul_zero M
      · change M • (φ P).2 = 0
        exact hTors_kill (φ P).2
    have hlin_n : ∀ c : Fin n → ℤ,
        (∑ i : Fin n, c i • freeBasis_n i) ∈ ellipticTorsionSubgroup W → c = 0 := by
      intro c hc
      obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
      have h1 := congrArg fstPhi hm_zero
      rw [map_nsmul, map_sum, map_zero] at h1
      have h0' : m • ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) = 0 := by
        have hconv :
            (∑ i : Fin n, fstPhi (c i • freeBasis_n i)) =
              ∑ i : Fin n, c i • Finsupp.single i (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul]
          change (c i • (φ (freeBasis_n i))).1 = _
          simp [freeBasis_n, φ.apply_symm_apply]
        rwa [hconv] at h1
      have h0'' : (∑ x : Fin n, c x • Finsupp.single x (1 : ℤ)) = 0 := by
        ext j
        have hj := congrArg (fun f : Fin n →₀ ℤ => f j) h0'
        dsimp only at hj
        rw [Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hj
        simpa using (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
      ext i
      have hi := congrArg (fun f : Fin n →₀ ℤ => f i) h0''
      simp only [Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
      simpa using hi
    have hd_n : NeronTateHeightData W n :=
      unconditionalNeronTateHeightData W freeBasis_n hgen_n
        (unconditionalNTPairing_gram_posDef W freeBasis_n hlin_n)
    have hr : Millennium.BSD.ellipticRank W = n :=
      bsd_ellipticRank_eq_of_neronTateHeightData W hd_n
    exact ⟨hr ▸ hd_n⟩
  exact Classical.choice hEx

end Imscribing.Millennium.BSDGlobalBridge

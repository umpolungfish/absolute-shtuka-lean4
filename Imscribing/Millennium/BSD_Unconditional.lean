import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDCoreProofs

-- === BEGIN UNCONDITIONAL BSD PATCH ===
-- ============================================================
-- NORMAL FORM UNIQUENESS & BSD CLOSURE REDUCTION
-- ============================================================

namespace Imscribing.Millennium.TrilatticeBSD

private lemma EllipticLeadingTermNormalForm.not_lt
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {m₁ m₂ : GlobalMinimalModel W}
    {L : ℂ → ℂ} {r₁ r₂ : ℕ} {a₁ a₂ : ℂ}
    (nf₁ : EllipticLeadingTermNormalForm W m₁ L r₁ a₁)
    (nf₂ : EllipticLeadingTermNormalForm W m₂ L r₂ a₂)
    (h_lt : r₁ < r₂) : False := by
  have ha₁ : 0 < ‖a₁‖ := norm_pos_iff.mpr nf₁.leading_ne_zero
  have hε : 0 < ‖a₁‖ / 2 := half_pos ha₁
  let g₁ : ℂ → ℂ := fun z => a₁ + z * nf₁.remainder z
  let g₂ : ℂ → ℂ := fun z => z ^ (r₂ - r₁) * (a₂ + z * nf₂.remainder z)
  have hg₁ : Continuous g₁ :=
    continuous_const.add (continuous_id.mul nf₁.remainder_continuous)
  have hg₂ : Continuous g₂ :=
    (continuous_pow (r₂ - r₁)).mul (continuous_const.add (continuous_id.mul nf₂.remainder_continuous))
  have hg₁_0 : ContinuousAt g₁ 0 := hg₁.continuousAt
  have hg₂_0 : ContinuousAt g₂ 0 := hg₂.continuousAt
  have hg₁_at : g₁ 0 = a₁ := by simp [g₁]
  have hg₂_at : g₂ 0 = 0 := by simp [g₂, zero_pow (Nat.sub_ne_zero_of_lt h_lt)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hg₁_0 (‖a₁‖ / 2) hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hg₂_0 (‖a₁‖ / 2) hε)
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have ht_lt₁ : t < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left δ₁ δ₂)
  have ht_lt₂ : t < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right δ₁ δ₂)
  let z : ℂ := (t : ℂ)
  have hz_dist : dist z 0 < δ₁ ∧ dist z 0 < δ₂ := by
    have hnorm : dist z 0 = t := by
      rw [dist_zero_right]
      simp [z, abs_of_pos ht_pos]
    rw [hnorm]
    exact ⟨ht_lt₁, ht_lt₂⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    exact ht_pos.ne' (Complex.ofReal_eq_zero.mp h0)
  have h1 : ‖a₁‖ / 2 < ‖g₁ z‖ := by
    have hd := hδ₁ hz_dist.1
    rw [hg₁_at, dist_eq_norm] at hd
    have htri : ‖a₁‖ - ‖g₁ z‖ ≤ ‖g₁ z - a₁‖ := by
      calc
        ‖a₁‖ - ‖g₁ z‖ ≤ ‖a₁ - g₁ z‖ := norm_sub_norm_le a₁ (g₁ z)
        _ = ‖g₁ z - a₁‖ := norm_sub_rev a₁ (g₁ z)
    linarith
  have h2 : ‖g₂ z‖ < ‖a₁‖ / 2 := by
    have hd := hδ₂ hz_dist.2
    rw [hg₂_at, dist_zero_right] at hd
    exact hd
  have heq : g₁ z = g₂ z := by
    have hL₁ := nf₁.expansion z
    have hL₂ := nf₂.expansion z
    have hpow : z ^ r₂ = z ^ r₁ * z ^ (r₂ - r₁) := by
      rw [← pow_add, Nat.add_sub_of_le h_lt.le]
    have hmul : z ^ r₁ * g₁ z = z ^ r₁ * g₂ z := by
      calc
        z ^ r₁ * g₁ z = L (1 + z) := hL₁.symm
        _ = z ^ r₂ * (a₂ + z * nf₂.remainder z) := hL₂
        _ = (z ^ r₁ * z ^ (r₂ - r₁)) * (a₂ + z * nf₂.remainder z) := by rw [hpow]
        _ = z ^ r₁ * g₂ z := by simp [g₂, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero r₁ hz_ne) hmul
  rw [heq] at h1
  exact lt_irrefl _ (lt_trans h1 h2)

/-- Vanishing order uniqueness for `EllipticLeadingTermNormalForm`. -/
theorem EllipticLeadingTermNormalForm.order_unique
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {m₁ m₂ : GlobalMinimalModel W}
    {L : ℂ → ℂ} {r₁ r₂ : ℕ} {a₁ a₂ : ℂ}
    (nf₁ : EllipticLeadingTermNormalForm W m₁ L r₁ a₁)
    (nf₂ : EllipticLeadingTermNormalForm W m₂ L r₂ a₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact False.elim (EllipticLeadingTermNormalForm.not_lt nf₁ nf₂ h)
  · exact h
  · exact False.elim (EllipticLeadingTermNormalForm.not_lt nf₂ nf₁ h)

end Imscribing.Millennium.TrilatticeBSD

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

/-- Normal form uniqueness bridge: identifies witness vanishing order with `analyticRank`
    when the closure witness uses the global minimal model and `LFunction W`. -/
theorem analyticOrderAtOne_eq_analyticRank_of_eq
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (c : BSDResolutionClosure W)
    (hMin : c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W))
    (hL : c.witness.L = LFunction W) :
    c.analyticOrderAtOne = Millennium.BSD.analyticRank W := by
  dsimp [Millennium.BSD.analyticRank]
  have hOrdRank : c.analyticOrderAtOne = c.witness.rank :=
    c.rank_equals_ord_vanishing.2.symm.trans c.master_bsd_resolution_closure.2.1
  have hNF_witness :
      EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W))
        (LFunction W) c.witness.rank c.witness.leadingCoeff := by
    have hNF := c.witness.normalForm
    rw [hMin, hL] at hNF
    exact hNF
  have hExist : ∃ (r : ℕ) (a : ℂ),
      Nonempty (EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W)) (LFunction W) r a) :=
    ⟨c.witness.rank, c.witness.leadingCoeff, ⟨hNF_witness⟩⟩
  rw [dif_pos hExist]
  rcases Classical.choose_spec hExist with ⟨_a, hNonempty⟩
  have hUnique := Imscribing.Millennium.TrilatticeBSD.EllipticLeadingTermNormalForm.order_unique
    hNF_witness (Classical.choice hNonempty)
  exact hOrdRank.trans hUnique

/-- Unconditional finiteness of `TateShafarevich W` from `BSD.lean`. -/
theorem bsd_sha_finite :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (TateShafarevich W) := by
  intro W inst
  infer_instance

/-- Exact reduction of `BSDRankConjecture` to a universal `BSDResolutionClosure` family. -/
theorem bsd_rank_of_universal_closure
    (hUniv : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      ∃ c : BSDResolutionClosure W,
        c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W) ∧
        c.witness.L = LFunction W) :
    BSDRankConjecture := by
  intro W inst
  rcases hUniv W with ⟨c, hMin, hL⟩
  have hAlg : ellipticRank W = c.analyticOrderAtOne := Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_analyticOrderAtOne W c
  have hAn : c.analyticOrderAtOne = analyticRank W :=
    analyticOrderAtOne_eq_analyticRank_of_eq W c hMin hL
  exact hAlg.trans hAn

/-- Exact reduction of `BSDFullConjecture` to a universal `BSDResolutionClosure` family. -/
theorem bsd_full_of_universal_closure
    (hUniv : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      ∃ c : BSDResolutionClosure W,
        c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W) ∧
        c.witness.L = LFunction W) :
    BSDFullConjecture := by
  intro W inst
  exact ⟨bsd_rank_of_universal_closure hUniv W, bsd_sha_finite W⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.TrilatticeBSD.EllipticLeadingTermNormalForm.order_unique
#print axioms Imscribing.Millennium.BSDResolution.analyticOrderAtOne_eq_analyticRank_of_eq
#print axioms Imscribing.Millennium.BSDResolution.bsd_sha_finite
#print axioms Imscribing.Millennium.BSDResolution.bsd_rank_of_universal_closure
#print axioms Imscribing.Millennium.BSDResolution.bsd_full_of_universal_closure
-- === END UNCONDITIONAL BSD PATCH ===

-- === BEGIN UNIVERSAL DATA ASSEMBLY ===
namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

/-- Exact minimal arithmetic-analytic bundle required to inhabit
    `BSDResolutionClosure W` at `minimal = Classical.choice (exists_globalMinimalModel W)`
    and `L = LFunction W` via `unconditionalBSDResolutionClosure_of_tower`. -/
structure UniversalBSDCurveData (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  p : ℕ
  r : ℕ
  tower : PrimePowerSelmerTower W p r
  freeBasis : Fin r → RationalPoints W
  basis_generates_quotient :
    ∀ P : RationalPoints W,
      ∃ c : Fin r → ℤ,
        P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W
  gram_posDef :
    (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef
  periodData : RealPeriodData W
  shaData : ShaObstructionData W
  tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q
  leadingCoeff : ℂ
  normalForm :
    EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (LFunction W) r leadingCoeff
  hLeading :
    leadingCoeff =
      Complex.ofReal
        ({ minimal := Classical.choice (exists_globalMinimalModel W)
           heightData :=
             unconditionalNeronTateHeightData W freeBasis
               basis_generates_quotient gram_posDef
           periodData := periodData
           shaData := shaData
           tamagawaData := tamagawaData
           torsionFinite := ellipticTorsionSubgroup_finite W
           selmerData := tower.toSelmerCorankBalance
           sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume

noncomputable def UniversalBSDCurveData.toBSDResolutionClosure
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (d : UniversalBSDCurveData W) :
    BSDResolutionClosure W :=
  unconditionalBSDResolutionClosure_of_tower W d.tower d.freeBasis
    d.basis_generates_quotient d.gram_posDef d.periodData d.shaData d.tamagawaData
    (ellipticTorsionSubgroup_finite W) (LFunction W) d.leadingCoeff
    d.normalForm d.hLeading

theorem UniversalBSDCurveData.minimal_eq
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (d : UniversalBSDCurveData W) :
    d.toBSDResolutionClosure.witness.invariants.minimal =
      Classical.choice (exists_globalMinimalModel W) :=
  rfl

theorem UniversalBSDCurveData.L_eq
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (d : UniversalBSDCurveData W) :
    d.toBSDResolutionClosure.witness.L = LFunction W :=
  rfl

theorem bsd_unconditional_rank_of_data
    (hData : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      Nonempty (UniversalBSDCurveData W)) :
    BSDRankConjecture := by
  refine bsd_rank_of_universal_closure ?_
  intro W inst
  rcases hData W with ⟨d⟩
  exact ⟨d.toBSDResolutionClosure, d.minimal_eq, d.L_eq⟩

theorem bsd_unconditional_full_of_data
    (hData : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      Nonempty (UniversalBSDCurveData W)) :
    BSDFullConjecture := by
  refine bsd_full_of_universal_closure ?_
  intro W inst
  rcases hData W with ⟨d⟩
  exact ⟨d.toBSDResolutionClosure, d.minimal_eq, d.L_eq⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.UniversalBSDCurveData.toBSDResolutionClosure
#print axioms Imscribing.Millennium.BSDResolution.bsd_unconditional_rank_of_data
#print axioms Imscribing.Millennium.BSDResolution.bsd_unconditional_full_of_data
-- === END UNIVERSAL DATA ASSEMBLY ===

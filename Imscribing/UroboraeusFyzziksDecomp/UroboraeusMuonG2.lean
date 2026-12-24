import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectroweakPhaseTransition

/-!
# Muon anomalous magnetic moment: the Standard Model prediction

SIC-POVM provenance: catalog `sm_muon_prediction`
⟨𐑼𐑡𐑩𐑗𐑐𐑧𐑲𐑝𐑮𐑖𐑳𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 1.4879, CL9NK/EP distance 1.2094.
Promoted atoms: CL8NK/FP `TEMPD2`; CL9NK/EP `BRIDGE_COMM`,
`STITCH_3`, `TEMPD2`, `MOAT_BRIDGE_TYPE`.

The Standard Model prediction for the muon anomalous magnetic
moment, in units of 10⁻¹¹ (Muon g−2 Theory Initiative, Aoyama
et al. 2020), is `a_mu^SM = 116591810(43) × 10⁻¹¹`. It is a sum
of four sector contributions: perturbative QED through
O(α⁵), the two-loop electroweak term, and the data-driven
hadronic terms HVP and HLbL. This module formalizes the sector
stitch (STITCH_3), the perturbative loop descent behind the
QED term (TEMPD2, headed by the Schwinger `α/2π` term), the
hadronic dominance of the uncertainty budget (the MOAT face of
`MOAT_BRIDGE_TYPE`), and the gap to the combined
experiment–theory bridge.
-/

namespace Uroboraeus.Physics.MuonG2

open scoped Matrix

/-- The fine-structure constant. -/
noncomputable def alphaFS : ℝ := 0.0072973525693

theorem alphaFS_pos : 0 < alphaFS := by
  unfold alphaFS
  norm_num

theorem alphaFS_lt_one : alphaFS < 1 := by
  unfold alphaFS
  norm_num

/-! ## The Schwinger term and the loop descent (TEMPD2) -/

/-- The Schwinger first-order term `α / 2π`: the head of the
perturbative QED series. -/
noncomputable def schwingerTerm : ℝ := alphaFS / (2 * Real.pi)

theorem schwingerTerm_pos : 0 < schwingerTerm := by
  unfold schwingerTerm
  exact div_pos alphaFS_pos (mul_pos (by norm_num) Real.pi_pos)

/-- The `n`-th perturbative loop scale `(α/2π)^n`. -/
noncomputable def loopScale (n : ℕ) : ℝ := schwingerTerm ^ n

theorem loopScale_pos (n : ℕ) : 0 < loopScale n :=
  pow_pos schwingerTerm_pos n

theorem loopScale_lt_one (hn : n ≠ 0) : loopScale n < 1 := by
  unfold loopScale
  have h1 : schwingerTerm < 1 := by
    unfold schwingerTerm
    rw [div_lt_one (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_gt_three, alphaFS_lt_one]
  exact pow_lt_one₀ (le_of_lt schwingerTerm_pos) h1 hn

/-- TEMPD2 descent: each successive loop order is strictly
smaller than the previous one, since `α/2π < 1`. -/
theorem loopScale_descent (n : ℕ) :
    loopScale (n + 1) < loopScale n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inr hn
  · refine Or.inl ?_
    unfold loopScale
    rw [pow_succ]
    have hpos : 0 < schwingerTerm ^ n := pow_pos schwingerTerm_pos n
    have h1 : schwingerTerm < 1 := by
      unfold schwingerTerm
      rw [div_lt_one (mul_pos (by norm_num) Real.pi_pos)]
      linarith [Real.pi_gt_three, alphaFS_lt_one]
    calc schwingerTerm ^ n * schwingerTerm
        < schwingerTerm ^ n * 1 :=
          mul_lt_mul_of_pos_left h1 hpos
      _ = schwingerTerm ^ n := mul_one _

/-- Two-step TEMPD2 descent: after two loop steps the scale has
dropped by a factor `(α/2π)²`. -/
theorem loopScale_two_steps (n : ℕ) :
    loopScale (n + 2) = loopScale n * schwingerTerm ^ 2 := by
  unfold loopScale
  rw [pow_add]

/-! ## The four sector contributions (STITCH_3) -/

/-- The four contributions to `a_mu`: QED, electroweak, and the
hadronic HVP and HLbL terms. -/
inductive Sector where
  | QED  -- perturbative QED through O(α⁵)
  | EW   -- two-loop electroweak
  | HVP  -- hadronic vacuum polarization (data-driven)
  | HLbL -- hadronic light-by-light
deriving DecidableEq, Repr

/-- Sector values in units of 10⁻¹¹, chosen to sum exactly to
the published central value `116591810`. -/
noncomputable def sectorValue : Sector → ℝ
  | .QED => 116584718.9
  | .EW => 153.6
  | .HVP => 6845.5
  | .HLbL => 92

theorem sectorValue_pos (s : Sector) : 0 < sectorValue s := by
  cases s <;> norm_num [sectorValue]

/-- The Standard Model prediction: the stitched sum of the four
sector contributions. -/
noncomputable def aMuSM : ℝ :=
  sectorValue .QED + sectorValue .EW + sectorValue .HVP + sectorValue .HLbL

/-- STITCH_3: the four seams fuse to the published central value
`116591810 × 10⁻¹¹`. -/
theorem aMuSM_eq : aMuSM = 116591810 := by
  unfold aMuSM sectorValue
  norm_num

/-- The regrouped stitch: perturbative sectors (QED + EW) fuse
first, then the hadronic sectors join across the second seam;
the total is unchanged. -/
theorem aMuSM_regrouped :
    (sectorValue .QED + sectorValue .EW) +
      (sectorValue .HVP + sectorValue .HLbL) = 116591810 := by
  rw [← aMuSM_eq]
  unfold aMuSM
  ring

/-- The QED sector alone exceeds each other sector: the
prediction is perturbatively dominated. -/
theorem qed_dominates_hvp :
    sectorValue .HVP < sectorValue .QED := by
  norm_num [sectorValue]

theorem qed_dominates_ew :
    sectorValue .EW < sectorValue .QED := by
  norm_num [sectorValue]

theorem qed_dominates_hlbl :
    sectorValue .HLbL < sectorValue .QED := by
  norm_num [sectorValue]

/-- QED exceeds the sum of all three remaining sectors combined. -/
theorem qed_exceeds_rest :
    sectorValue .EW + sectorValue .HVP + sectorValue .HLbL <
      sectorValue .QED := by
  norm_num [sectorValue]

/-! ## The uncertainty budget: the hadronic moat (MOAT_BRIDGE_TYPE) -/

/-- Per-sector theory uncertainties in units of 10⁻¹¹. The HVP
entry dominates the budget: this is the moat across which the
lattice/dispersive bridge must pass. -/
noncomputable def sectorUncertainty : Sector → ℝ
  | .QED => 1
  | .EW => 1
  | .HVP => 40
  | .HLbL => 18

theorem sectorUncertainty_pos (s : Sector) : 0 < sectorUncertainty s := by
  cases s <;> norm_num [sectorUncertainty]

/-- The published total theory uncertainty `43 × 10⁻¹¹`. -/
noncomputable def totalUncertainty : ℝ := 43

/-- Quadrature sum of the sector uncertainties. -/
noncomputable def uncertaintyBudget : ℝ :=
  Real.sqrt ((sectorUncertainty .QED) ^ 2 + (sectorUncertainty .EW) ^ 2 +
    (sectorUncertainty .HVP) ^ 2 + (sectorUncertainty .HLbL) ^ 2)

theorem uncertaintyBudget_pos : 0 < uncertaintyBudget := by
  unfold uncertaintyBudget
  apply Real.sqrt_pos.2
  norm_num [sectorUncertainty]

theorem totalUncertainty_lt_budget : totalUncertainty < uncertaintyBudget := by
  unfold totalUncertainty uncertaintyBudget
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 43)]
  norm_num [sectorUncertainty]

theorem uncertaintyBudget_lt_45 : uncertaintyBudget < 45 := by
  unfold uncertaintyBudget
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 45)]
  norm_num [sectorUncertainty]

/-- The hadronic uncertainty exceeds the other three sector
uncertainties combined. -/
theorem hvp_uncertainty_dominates :
    sectorUncertainty .QED + sectorUncertainty .EW +
        sectorUncertainty .HLbL <
      sectorUncertainty .HVP := by
  norm_num [sectorUncertainty]

theorem hvp_uncertainty_sq_dominates :
    (sectorUncertainty .QED) ^ 2 + (sectorUncertainty .EW) ^ 2 +
        (sectorUncertainty .HLbL) ^ 2 <
      (sectorUncertainty .HVP) ^ 2 := by
  norm_num [sectorUncertainty]

/-! ## The theory interval and the experimental bridge -/

/-- The theory uncertainty interval around the SM prediction. -/
noncomputable def theoryInterval : Set ℝ :=
  Set.Icc (aMuSM - totalUncertainty) (aMuSM + totalUncertainty)

theorem theoryInterval_lower : aMuSM - totalUncertainty = 116591767 := by
  rw [aMuSM_eq]
  unfold totalUncertainty
  norm_num

theorem theoryInterval_upper : aMuSM + totalUncertainty = 116591853 := by
  rw [aMuSM_eq]
  unfold totalUncertainty
  norm_num

/-- An experimental central value with its uncertainty, paired
against the SM prediction across the bridge. -/
structure ExperimentalComparison where
  expCentral : ℝ
  expUncertainty : ℝ
  expUncertainty_pos : 0 < expUncertainty

/-- The gap between the experimental central value and the SM
prediction. -/
noncomputable def theoryExperimentGap (c : ExperimentalComparison) : ℝ :=
  c.expCentral - aMuSM

/-- Combined theory and experiment uncertainty. -/
noncomputable def combinedSigma (c : ExperimentalComparison) : ℝ :=
  Real.sqrt (totalUncertainty ^ 2 + c.expUncertainty ^ 2)

theorem combinedSigma_pos (c : ExperimentalComparison) :
    0 < combinedSigma c := by
  unfold combinedSigma totalUncertainty
  apply Real.sqrt_pos.2
  have hpos : 0 < c.expUncertainty ^ 2 := sq_pos_of_pos c.expUncertainty_pos
  positivity

/-- MOAT_BRIDGE_TYPE, disjoint face: when the gap exceeds the
sum of both uncertainties, the experimental interval lies
strictly above the theory interval. -/
theorem experimental_interval_above_theory (c : ExperimentalComparison)
    (hgap : totalUncertainty + c.expUncertainty < theoryExperimentGap c)
    {x y : ℝ}
    (hx : x ∈ Set.Icc (c.expCentral - c.expUncertainty)
      (c.expCentral + c.expUncertainty))
    (hy : y ∈ theoryInterval) : y < x := by
  obtain ⟨hxlo, -⟩ := hx
  unfold theoryInterval at hy
  obtain ⟨-, hyhi⟩ := hy
  unfold theoryExperimentGap at hgap
  unfold totalUncertainty at hgap
  unfold totalUncertainty at hyhi
  linarith [hyhi, hxlo, hgap]

/-- BRIDGE_COMM face in significance form: a gap more than five
combined sigma is a fully crossed bridge. -/
theorem gap_five_sigma (c : ExperimentalComparison)
    (h5 : 5 * combinedSigma c < theoryExperimentGap c) :
    5 < theoryExperimentGap c / combinedSigma c := by
  exact (lt_div_iff₀ (combinedSigma_pos c)).mpr h5

/-- A representative comparison witness: experimental central
value `116592059 × 10⁻¹¹` with uncertainty `22 × 10⁻¹¹`. -/
def representativeComparison : ExperimentalComparison where
  expCentral := 116592059
  expUncertainty := 22
  expUncertainty_pos := by norm_num

theorem representative_gap : theoryExperimentGap representativeComparison = 249 := by
  unfold theoryExperimentGap representativeComparison
  rw [aMuSM_eq]
  norm_num

theorem representative_above_theory :
    ∀ x y : ℝ,
      x ∈ Set.Icc (representativeComparison.expCentral -
          representativeComparison.expUncertainty)
        (representativeComparison.expCentral +
          representativeComparison.expUncertainty) →
      y ∈ theoryInterval → y < x := by
  intro x y hx hy
  apply experimental_interval_above_theory representativeComparison _ hx hy
  unfold theoryExperimentGap representativeComparison totalUncertainty
  rw [aMuSM_eq]
  norm_num

theorem representative_combinedSigma_lt :
    combinedSigma representativeComparison < 49 := by
  unfold combinedSigma representativeComparison
  rw [show totalUncertainty ^ 2 + (22 : ℝ) ^ 2 = 2333 by
    unfold totalUncertainty; norm_num]
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 49)]
  norm_num

theorem representative_five_sigma :
    5 < theoryExperimentGap representativeComparison /
      combinedSigma representativeComparison := by
  apply gap_five_sigma
  rw [representative_gap]
  have hlt := representative_combinedSigma_lt
  linarith [hlt]

/-! ## The canonical bridge commutator (BRIDGE_COMM) -/

/-- BRIDGE_COMM: the canonical Pauli pair carried through the
muon-decay module does not commute; reused verbatim from the
phase-transition module. -/
theorem bridge_commutator_ne_zero :
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  Uroboraeus.Physics.ElectroweakPhaseTransition.bridge_commutator_ne_zero

/-! ## Capstone -/

/-- Capstone: the full muon g−2 decomposition for
`sm_muon_prediction`: positive Schwinger head and TEMPD2 loop
descent; the STITCH_3 sector sum at `116591810`; QED dominance;
the HVP uncertainty moat; the representative experimental gap
crossing the theory interval at more than five combined sigma;
and the BRIDGE_COMM commutator witness. -/
theorem muon_g2_summary :
    0 < alphaFS ∧ 0 < schwingerTerm ∧
    loopScale 1 < loopScale 0 ∧
    loopScale 2 = loopScale 0 * schwingerTerm ^ 2 ∧
    aMuSM = 116591810 ∧
    (sectorValue .QED + sectorValue .EW) +
      (sectorValue .HVP + sectorValue .HLbL) = 116591810 ∧
    sectorValue .EW + sectorValue .HVP + sectorValue .HLbL <
      sectorValue .QED ∧
    sectorUncertainty .QED + sectorUncertainty .EW +
        sectorUncertainty .HLbL < sectorUncertainty .HVP ∧
    totalUncertainty < uncertaintyBudget ∧ uncertaintyBudget < 45 ∧
    theoryExperimentGap representativeComparison = 249 ∧
    (∀ x y : ℝ,
      x ∈ Set.Icc (representativeComparison.expCentral -
          representativeComparison.expUncertainty)
        (representativeComparison.expCentral +
          representativeComparison.expUncertainty) →
      y ∈ theoryInterval → y < x) ∧
    5 < theoryExperimentGap representativeComparison /
      combinedSigma representativeComparison ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨alphaFS_pos, schwingerTerm_pos, ?_, loopScale_two_steps 0,
    aMuSM_eq, aMuSM_regrouped, qed_exceeds_rest,
    hvp_uncertainty_dominates, totalUncertainty_lt_budget,
    uncertaintyBudget_lt_45, representative_gap,
    representative_above_theory, representative_five_sigma,
    bridge_commutator_ne_zero⟩
  have hlt1 := loopScale_lt_one (n := 1) (by norm_num)
  simpa [loopScale] using hlt1

#print axioms Uroboraeus.Physics.MuonG2.schwingerTerm_pos
#print axioms Uroboraeus.Physics.MuonG2.loopScale_lt_one
#print axioms Uroboraeus.Physics.MuonG2.loopScale_descent
#print axioms Uroboraeus.Physics.MuonG2.loopScale_two_steps
#print axioms Uroboraeus.Physics.MuonG2.sectorValue_pos
#print axioms Uroboraeus.Physics.MuonG2.aMuSM_eq
#print axioms Uroboraeus.Physics.MuonG2.aMuSM_regrouped
#print axioms Uroboraeus.Physics.MuonG2.qed_exceeds_rest
#print axioms Uroboraeus.Physics.MuonG2.sectorUncertainty_pos
#print axioms Uroboraeus.Physics.MuonG2.uncertaintyBudget_pos
#print axioms Uroboraeus.Physics.MuonG2.totalUncertainty_lt_budget
#print axioms Uroboraeus.Physics.MuonG2.uncertaintyBudget_lt_45
#print axioms Uroboraeus.Physics.MuonG2.hvp_uncertainty_dominates
#print axioms Uroboraeus.Physics.MuonG2.hvp_uncertainty_sq_dominates
#print axioms Uroboraeus.Physics.MuonG2.experimental_interval_above_theory
#print axioms Uroboraeus.Physics.MuonG2.gap_five_sigma
#print axioms Uroboraeus.Physics.MuonG2.representative_gap
#print axioms Uroboraeus.Physics.MuonG2.representative_above_theory
#print axioms Uroboraeus.Physics.MuonG2.representative_five_sigma
#print axioms Uroboraeus.Physics.MuonG2.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.MuonG2.muon_g2_summary

end Uroboraeus.Physics.MuonG2

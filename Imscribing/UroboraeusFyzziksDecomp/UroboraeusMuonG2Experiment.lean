import Imscribing.UroboraeusFyzziksDecomp.UroboraeusLatticeHVP

/-!
# The muon g-2 experiment: the Fermilab 2025 final result

SIC-POVM provenance: catalog `muon_g2_experiment`
⟨𐑨𐑶𐑩𐑗𐑐𐑧𐑲𐑠⊙𐑖𐑳𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 0.892, CL9NK/EP distance 1.1621.
Promoted atoms: CL8NK/FP `SEQAX`, `PHI_C`, `TEMPD2`;
CL9NK/EP `BRIDGE_COMM`, `SEQAX`, `PHI_C`, `TEMPD2`,
`MOAT_BRIDGE_TYPE`.

The experiment reads the anomalous precession in a storage
ring across three generations, CERN, BNL, and Fermilab. The
final Fermilab 2025 result is `a_mu = 116592070.5(114) x
10^-11` at 0.127 ppm. This module formalizes the generation
sequence and its uncertainty descent (SEQAX, TEMPD2), the
PHI_C round trip between theory and experiment, and the
MOAT_BRIDGE_TYPE split: the dispersive theory interval lies
strictly below the experimental interval (the moat), while
the lattice prediction lands inside the experimental interval
(the bridge).
-/

namespace Uroboraeus.Physics.MuonG2Experiment

open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP

/-! ## The generation sequence (SEQAX, TEMPD2) -/

/-- The three experimental generations. -/
inductive Generation where
  | CERN
  | BNL
  | Fermilab
deriving DecidableEq, Repr

/-- Per-generation measurement uncertainty in ppb: CERN-era
7200 ppb, BNL 540 ppb, Fermilab final 127 ppb (0.127 ppm). -/
noncomputable def generationUncertainty : Generation → ℝ
  | .CERN => 7200
  | .BNL => 540
  | .Fermilab => 127

theorem generationUncertainty_pos (g : Generation) :
    0 < generationUncertainty g := by
  cases g <;> norm_num [generationUncertainty]

/-- SEQAX descent: each generation is strictly more precise
than the previous one. -/
theorem fermilab_lt_bnl :
    generationUncertainty .Fermilab < generationUncertainty .BNL := by
  norm_num [generationUncertainty]

theorem bnl_lt_cern :
    generationUncertainty .BNL < generationUncertainty .CERN := by
  norm_num [generationUncertainty]

theorem fermilab_lt_cern :
    generationUncertainty .Fermilab < generationUncertainty .CERN := by
  norm_num [generationUncertainty]

/-- TEMPD2 two-step descent: the Fermilab uncertainty is the
CERN uncertainty scaled by the two successive generation
factors. -/
theorem generation_two_steps :
    generationUncertainty .Fermilab =
      generationUncertainty .CERN *
        (generationUncertainty .BNL / generationUncertainty .CERN) *
        (generationUncertainty .Fermilab /
          generationUncertainty .BNL) := by
  norm_num [generationUncertainty]

theorem fermilab_over_cern_lt_one :
    generationUncertainty .Fermilab / generationUncertainty .CERN < 1 := by
  rw [div_lt_one (by norm_num [generationUncertainty])]
  exact fermilab_lt_cern

/-! ## The Fermilab 2025 final result -/

/-- The Fermilab 2025 final comparison:
`a_mu = 116592070.5(114) x 10^-11`. -/
def fermilab2025 : ExperimentalComparison where
  expCentral := 116592070.5
  expUncertainty := 114
  expUncertainty_pos := by norm_num

theorem fermilab2025_central :
    fermilab2025.expCentral = 116592070.5 := rfl

theorem fermilab2025_uncertainty :
    fermilab2025.expUncertainty = 114 := rfl

/-- The gap between the Fermilab central value and the SM
prediction. -/
noncomputable def gap2025 : ℝ := theoryExperimentGap fermilab2025

theorem gap2025_eq : gap2025 = 260.5 := by
  unfold gap2025 theoryExperimentGap
  rw [aMuSM_eq]
  norm_num [fermilab2025]

theorem gap2025_pos : 0 < gap2025 := by
  rw [gap2025_eq]
  norm_num

/-- PHI_C round trip: adding the gap to the prediction and
subtracting it back recovers the prediction. -/
theorem theory_roundtrip_2025 :
    aMuSM + gap2025 - gap2025 = aMuSM := by ring

theorem theory_plus_gap :
    aMuSM + gap2025 = fermilab2025.expCentral := by
  rw [aMuSM_eq, gap2025_eq]
  norm_num [fermilab2025]

/-! ## Tension in combined sigma -/

/-- Combined sigma of the 2025 comparison, in quadrature. -/
noncomputable def combinedSigma2025 : ℝ := combinedSigma fermilab2025

theorem combinedSigma2025_eq :
    combinedSigma2025 = Real.sqrt 14845 := by
  unfold combinedSigma2025 combinedSigma fermilab2025 totalUncertainty
  norm_num

theorem combinedSigma2025_gt_121 : 121 < combinedSigma2025 := by
  rw [combinedSigma2025_eq, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 121)]
  norm_num

theorem combinedSigma2025_lt_122 : combinedSigma2025 < 122 := by
  rw [combinedSigma2025_eq, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 122)]
  norm_num

/-- The 2025 tension lies between two and two and a fifth
combined sigma. -/
theorem tension2025_between_two :
    2 < gap2025 / combinedSigma2025 ∧
      gap2025 / combinedSigma2025 < 2.2 := by
  have hpos : 0 < combinedSigma2025 :=
    lt_trans (by norm_num) combinedSigma2025_gt_121
  constructor
  · rw [lt_div_iff₀ hpos, gap2025_eq]
    have h := combinedSigma2025_lt_122
    linarith [h]
  · rw [div_lt_iff₀ hpos, gap2025_eq]
    have h := combinedSigma2025_gt_121
    linarith [h]

/-- Legacy tension: against the tighter Run-combined
experimental uncertainty of the representative comparison, the
same gap crosses five combined sigma. -/
theorem legacy_tension_five_sigma :
    5 < gap2025 / combinedSigma representativeComparison ∧
      gap2025 / combinedSigma representativeComparison < 5.5 := by
  have hlt : combinedSigma representativeComparison < 49 :=
    representative_combinedSigma_lt
  have hpos := combinedSigma_pos representativeComparison
  constructor
  · rw [lt_div_iff₀ hpos, gap2025_eq]
    linarith [hlt]
  · rw [div_lt_iff₀ hpos, gap2025_eq]
    have hge : 48 ≤ combinedSigma representativeComparison := by
      unfold combinedSigma representativeComparison totalUncertainty
      rw [show (43 : ℝ) ^ 2 + (22 : ℝ) ^ 2 = 2333 by norm_num]
      apply Real.le_sqrt_of_sq_le
      norm_num
    linarith [hge]

/-! ## MOAT_BRIDGE_TYPE: disjoint moat, crossed bridge -/

/-- Every theory-interval point lies strictly below every
2025 experimental-interval point: the dispersive prediction
and the measurement are disjoint (moat face). -/
theorem theory_below_experiment2025 :
    ∀ x y : ℝ,
      y ∈ theoryInterval →
      x ∈ Set.Icc (fermilab2025.expCentral - fermilab2025.expUncertainty)
        (fermilab2025.expCentral + fermilab2025.expUncertainty) → y < x := by
  intro x y hy hx
  obtain ⟨hxlo, -⟩ := hx
  unfold theoryInterval at hy
  obtain ⟨-, hyhi⟩ := hy
  have h1 : fermilab2025.expCentral = 116592070.5 := fermilab2025_central
  have h2 : fermilab2025.expUncertainty = 114 := fermilab2025_uncertainty
  have h3 : aMuSM + totalUncertainty = 116591853 := theoryInterval_upper
  linarith [hxlo, hyhi, h1, h2, h3]

/-- The lattice prediction lies inside the 2025 experimental
interval: the bridge face is crossed. -/
theorem lattice_prediction_in_2025_interval :
    aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
      fermilab2025.expUncertainty)
      (fermilab2025.expCentral + fermilab2025.expUncertainty) := by
  rw [aMuLattice_eq]
  unfold fermilab2025
  constructor <;> norm_num

/-- The lattice prediction lies below the experimental central
value by 31 units. -/
theorem lattice_below_central2025 :
    fermilab2025.expCentral - aMuLattice = 31 := by
  rw [aMuLattice_eq]
  unfold fermilab2025
  norm_num

/-- The SM prediction lies below the experimental central value
by 260.5 units: the gap2025. -/
theorem sm_below_central2025 :
    fermilab2025.expCentral - aMuSM = 260.5 := by
  have h1 : fermilab2025.expCentral = 116592070.5 := fermilab2025_central
  rw [aMuSM_eq, h1]
  norm_num

/-- The six-face comparison: the lattice prediction is strictly
closer to the 2025 central value than the dispersive
prediction is. -/
theorem lattice_closer_2025 :
    fermilab2025.expCentral - aMuLattice < gap2025 := by
  rw [lattice_below_central2025, gap2025_eq]
  norm_num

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

/-- Capstone: the full muon g−2 experiment decomposition for
`muon_g2_experiment`: the SEQAX generation descent and its
TEMPD2 two-step composition; the PHI_C theory round trip at
gap 260.5; combined-sigma tension between 2 and 2.2 (and the
legacy five-sigma reading); the MOAT_BRIDGE_TYPE split:
dispersive theory disjoint below the 2025 interval while the
lattice prediction lands inside it, 31 below central and
strictly closer than the dispersive prediction; and the
BRIDGE_COMM commutator witness. -/
theorem muon_g2_experiment_summary :
    generationUncertainty .Fermilab < generationUncertainty .BNL ∧
    generationUncertainty .BNL < generationUncertainty .CERN ∧
    generationUncertainty .Fermilab =
      generationUncertainty .CERN *
        (generationUncertainty .BNL / generationUncertainty .CERN) *
        (generationUncertainty .Fermilab /
          generationUncertainty .BNL) ∧
    gap2025 = 260.5 ∧
    aMuSM + gap2025 - gap2025 = aMuSM ∧
    aMuSM + gap2025 = fermilab2025.expCentral ∧
    2 < gap2025 / combinedSigma2025 ∧
    gap2025 / combinedSigma2025 < 2.2 ∧
    5 < gap2025 / combinedSigma representativeComparison ∧
    (∀ x y : ℝ,
      y ∈ theoryInterval →
      x ∈ Set.Icc (fermilab2025.expCentral - fermilab2025.expUncertainty)
        (fermilab2025.expCentral + fermilab2025.expUncertainty) → y < x) ∧
    aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
      fermilab2025.expUncertainty)
      (fermilab2025.expCentral + fermilab2025.expUncertainty) ∧
    fermilab2025.expCentral - aMuLattice = 31 ∧
    fermilab2025.expCentral - aMuLattice < gap2025 ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨fermilab_lt_bnl, bnl_lt_cern, generation_two_steps,
    gap2025_eq, theory_roundtrip_2025, theory_plus_gap,
    tension2025_between_two.1, tension2025_between_two.2,
    legacy_tension_five_sigma.1, theory_below_experiment2025,
    lattice_prediction_in_2025_interval, lattice_below_central2025,
    lattice_closer_2025, bridge_commutator_ne_zero⟩

#print axioms Uroboraeus.Physics.MuonG2Experiment.generationUncertainty_pos
#print axioms Uroboraeus.Physics.MuonG2Experiment.fermilab_lt_bnl
#print axioms Uroboraeus.Physics.MuonG2Experiment.bnl_lt_cern
#print axioms Uroboraeus.Physics.MuonG2Experiment.generation_two_steps
#print axioms Uroboraeus.Physics.MuonG2Experiment.fermilab2025_central
#print axioms Uroboraeus.Physics.MuonG2Experiment.gap2025_eq
#print axioms Uroboraeus.Physics.MuonG2Experiment.gap2025_pos
#print axioms Uroboraeus.Physics.MuonG2Experiment.theory_roundtrip_2025
#print axioms Uroboraeus.Physics.MuonG2Experiment.theory_plus_gap
#print axioms Uroboraeus.Physics.MuonG2Experiment.combinedSigma2025_eq
#print axioms Uroboraeus.Physics.MuonG2Experiment.combinedSigma2025_gt_121
#print axioms Uroboraeus.Physics.MuonG2Experiment.combinedSigma2025_lt_122
#print axioms Uroboraeus.Physics.MuonG2Experiment.tension2025_between_two
#print axioms Uroboraeus.Physics.MuonG2Experiment.legacy_tension_five_sigma
#print axioms Uroboraeus.Physics.MuonG2Experiment.theory_below_experiment2025
#print axioms Uroboraeus.Physics.MuonG2Experiment.lattice_prediction_in_2025_interval
#print axioms Uroboraeus.Physics.MuonG2Experiment.lattice_below_central2025
#print axioms Uroboraeus.Physics.MuonG2Experiment.lattice_closer_2025
#print axioms Uroboraeus.Physics.MuonG2Experiment.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.MuonG2Experiment.muon_g2_experiment_summary

end Uroboraeus.Physics.MuonG2Experiment

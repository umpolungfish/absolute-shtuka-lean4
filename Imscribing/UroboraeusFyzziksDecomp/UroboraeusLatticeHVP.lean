import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonG2

/-!
# Lattice QCD hadronic vacuum polarization

SIC-POVM provenance: catalog `lattice_qcd_hvp`
⟨𐑼𐑶𐑩𐑗𐑐𐑤𐑔𐑝⊙𐑒𐑕𐑷⟩, ouroboricity tier O1/O1,
CL8NK/FP distance 1.265, CL9NK/EP distance 1.3102.
Promoted atoms: CL8NK/FP `PHI_C`; CL9NK/EP `BRIDGE_COMM`,
`BRIDGE_EXIST`, `STITCH_3`, `PHI_C`.

The BMW collaboration lattice computation (Borsanyi et al.
2021, Nature) gives `a_mu^HVP(lattice) = 7075(55) x 10^-11`,
sitting between the Theory Initiative dispersive value
`6845.5(40)` and the value implied by experiment. This module
formalizes the lattice-dispersive separation and the
disjointness of their uncertainty intervals (the moat face),
the STITCH_3 recomputation of the full prediction with the
lattice HVP sector swapped in, the BRIDGE_EXIST landing:
the experimental central value implies an HVP contribution
inside the lattice interval, collapsing the residual gap.
-/

namespace Uroboraeus.Physics.LatticeHVP

open Uroboraeus.Physics.MuonG2

/-- The BMW lattice central value, in units of 10^-11. -/
noncomputable def latticeHVP : ℝ := 7075

/-- The BMW lattice uncertainty, in units of 10^-11. -/
noncomputable def latticeUncertainty : ℝ := 55

theorem latticeHVP_pos : 0 < latticeHVP := by
  unfold latticeHVP
  norm_num

theorem latticeUncertainty_pos : 0 < latticeUncertainty := by
  unfold latticeUncertainty
  norm_num

/-- The dispersive HVP sector of the Theory Initiative sum,
carried over from the muon g-2 module. -/
noncomputable def dispersiveHVP : ℝ := sectorValue .HVP

theorem dispersiveHVP_eq : dispersiveHVP = 6845.5 := by
  unfold dispersiveHVP
  norm_num [sectorValue]

/-- The lattice-dispersive separation. -/
noncomputable def hvpSeparation : ℝ := latticeHVP - dispersiveHVP

theorem hvpSeparation_eq : hvpSeparation = 229.5 := by
  unfold hvpSeparation latticeHVP dispersiveHVP
  norm_num [sectorValue]

theorem hvpSeparation_pos : 0 < hvpSeparation := by
  rw [hvpSeparation_eq]
  norm_num

theorem lattice_above_dispersive : dispersiveHVP < latticeHVP := by
  have h : 0 < hvpSeparation := hvpSeparation_pos
  unfold hvpSeparation at h
  linarith [h]

/-! ## Interval disjointness: the dispersive-lattice moat -/

/-- The dispersive HVP uncertainty interval `6845.5 ± 40`. -/
noncomputable def dispersiveInterval : Set ℝ :=
  Set.Icc (dispersiveHVP - sectorUncertainty .HVP)
    (dispersiveHVP + sectorUncertainty .HVP)

/-- The lattice HVP uncertainty interval `7075 ± 55`. -/
noncomputable def latticeInterval : Set ℝ :=
  Set.Icc (latticeHVP - latticeUncertainty)
    (latticeHVP + latticeUncertainty)

theorem dispersiveInterval_upper :
    dispersiveHVP + sectorUncertainty .HVP = 6885.5 := by
  rw [dispersiveHVP_eq]
  norm_num [sectorUncertainty]

theorem latticeInterval_lower :
    latticeHVP - latticeUncertainty = 7020 := by
  unfold latticeHVP latticeUncertainty
  norm_num

/-- The two HVP determinations are disjoint: every dispersive
value lies strictly below every lattice value. -/
theorem hvp_intervals_disjoint :
    ∀ x y : ℝ, x ∈ dispersiveInterval → y ∈ latticeInterval → x < y := by
  intro x y hx hy
  obtain ⟨-, hxhi⟩ := hx
  obtain ⟨hylo, -⟩ := hy
  have h1 : dispersiveHVP + sectorUncertainty .HVP = 6885.5 :=
    dispersiveInterval_upper
  have h2 : latticeHVP - latticeUncertainty = 7020 :=
    latticeInterval_lower
  linarith [hxhi, hylo, h1, h2]

/-- Combined uncertainty of the lattice-dispersive comparison,
in quadrature. -/
noncomputable def combinedHvpSigma : ℝ :=
  Real.sqrt ((sectorUncertainty .HVP) ^ 2 + latticeUncertainty ^ 2)

theorem combinedHvpSigma_pos : 0 < combinedHvpSigma := by
  unfold combinedHvpSigma
  apply Real.sqrt_pos.2
  norm_num [sectorUncertainty, latticeUncertainty]

theorem combinedHvpSigma_gt_68 : 68 < combinedHvpSigma := by
  unfold combinedHvpSigma
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 68)]
  norm_num [sectorUncertainty, latticeUncertainty]

theorem combinedHvpSigma_lt_76_5 : combinedHvpSigma < 76.5 := by
  unfold combinedHvpSigma
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 76.5)]
  norm_num [sectorUncertainty, latticeUncertainty]

/-- The lattice-dispersive separation is between three and four
combined sigma. -/
theorem hvpSeparation_between_three_four_sigma :
    3 < hvpSeparation / combinedHvpSigma ∧
      hvpSeparation / combinedHvpSigma < 4 := by
  constructor
  · rw [lt_div_iff₀ combinedHvpSigma_pos]
    rw [hvpSeparation_eq]
    have h := combinedHvpSigma_lt_76_5
    linarith [h]
  · rw [div_lt_iff₀ combinedHvpSigma_pos]
    rw [hvpSeparation_eq]
    have h := combinedHvpSigma_gt_68
    linarith [h]

/-! ## STITCH_3: the recomputed prediction with the lattice sector -/

/-- The full prediction with the dispersive HVP sector swapped
for the lattice value: the stitch re-fuses identically. -/
noncomputable def aMuLattice : ℝ :=
  sectorValue .QED + sectorValue .EW + latticeHVP + sectorValue .HLbL

theorem aMuLattice_eq : aMuLattice = 116592039.5 := by
  rw [aMuLattice]
  norm_num [sectorValue, latticeHVP]

/-- PHI_C: swapping the HVP sector in and back out recovers the
dispersive prediction exactly (μ ∘ δ = id on the sector slot). -/
theorem sector_roundtrip :
    aMuSM - sectorValue .HVP + sectorValue .HVP = aMuSM := by ring

theorem lattice_uplift_eq :
    aMuLattice - aMuSM = 229.5 := by
  rw [aMuLattice_eq, aMuSM_eq]
  norm_num

theorem aMuLattice_above_sm : aMuSM < aMuLattice := by
  have h := lattice_uplift_eq
  linarith [h]

/-! ## BRIDGE_EXIST: the experiment-implied HVP lands on the lattice -/

/-- The HVP contribution implied by the experimental central
value, given the remaining three sectors:
`a_exp - (QED + EW + HLbL)`. -/
noncomputable def impliedHVPexp (c : ExperimentalComparison) : ℝ :=
  c.expCentral - (sectorValue .QED + sectorValue .EW + sectorValue .HLbL)

theorem impliedHVPexp_representative :
    impliedHVPexp representativeComparison = 7094.5 := by
  unfold impliedHVPexp representativeComparison
  norm_num [sectorValue]

/-- BRIDGE_EXIST: the experiment-implied HVP lies inside the
lattice uncertainty interval. -/
theorem implied_lands_in_lattice :
    impliedHVPexp representativeComparison ∈ latticeInterval := by
  unfold latticeInterval
  have h1 : impliedHVPexp representativeComparison = 7094.5 :=
    impliedHVPexp_representative
  have h2 : latticeHVP - latticeUncertainty = 7020 := latticeInterval_lower
  have h3 : latticeHVP + latticeUncertainty = 7130 := by
    unfold latticeHVP latticeUncertainty
    norm_num
  constructor <;> linarith [h1, h2, h3]

/-- The residual gap collapses when the lattice HVP replaces
the dispersive one: the lattice prediction sits 19.5 units
from the experimental central value. -/
theorem residual_gap_after_lattice :
    representativeComparison.expCentral - aMuLattice = 19.5 := by
  rw [aMuLattice_eq]
  unfold representativeComparison
  norm_num

theorem residual_within_combined_exp :
    representativeComparison.expCentral - aMuLattice <
      representativeComparison.expUncertainty := by
  rw [residual_gap_after_lattice]
  unfold representativeComparison
  norm_num

/-- The lattice prediction lies inside the experimental
interval: the bridge is crossed. -/
theorem lattice_prediction_in_exp_interval :
    aMuLattice ∈ Set.Icc (representativeComparison.expCentral -
      representativeComparison.expUncertainty)
      (representativeComparison.expCentral +
        representativeComparison.expUncertainty) := by
  have h := residual_gap_after_lattice
  have hu : representativeComparison.expUncertainty = 22 := rfl
  rw [aMuLattice_eq]
  unfold representativeComparison
  constructor <;> norm_num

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

/-- Capstone: the full lattice-HVP decomposition for
`lattice_qcd_hvp`: positive lattice value and uncertainty;
the 229.5 separation from the dispersive value; disjoint
uncertainty intervals (moat face); a 3-to-4 combined-sigma
separation; the STITCH_3 recomputed prediction at
`116592039.5` with the sector round trip; the BRIDGE_EXIST
landing of the experiment-implied HVP `7094.5` inside the
lattice interval; the collapsed 19.5 residual gap with the
lattice prediction inside the experimental interval; and the
BRIDGE_COMM commutator witness. -/
theorem lattice_hvp_summary :
    0 < latticeHVP ∧ 0 < latticeUncertainty ∧
    hvpSeparation = 229.5 ∧ dispersiveHVP < latticeHVP ∧
    (∀ x y : ℝ, x ∈ dispersiveInterval → y ∈ latticeInterval → x < y) ∧
    3 < hvpSeparation / combinedHvpSigma ∧
    hvpSeparation / combinedHvpSigma < 4 ∧
    aMuLattice = 116592039.5 ∧
    aMuSM - sectorValue .HVP + sectorValue .HVP = aMuSM ∧
    aMuLattice - aMuSM = 229.5 ∧
    impliedHVPexp representativeComparison = 7094.5 ∧
    impliedHVPexp representativeComparison ∈ latticeInterval ∧
    representativeComparison.expCentral - aMuLattice = 19.5 ∧
    representativeComparison.expCentral - aMuLattice <
      representativeComparison.expUncertainty ∧
    aMuLattice ∈ Set.Icc (representativeComparison.expCentral -
      representativeComparison.expUncertainty)
      (representativeComparison.expCentral +
        representativeComparison.expUncertainty) ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨latticeHVP_pos, latticeUncertainty_pos, hvpSeparation_eq,
    lattice_above_dispersive, hvp_intervals_disjoint, ?_, ?_,
    aMuLattice_eq, sector_roundtrip, lattice_uplift_eq,
    impliedHVPexp_representative, implied_lands_in_lattice,
    residual_gap_after_lattice, residual_within_combined_exp,
    lattice_prediction_in_exp_interval, bridge_commutator_ne_zero⟩
  · exact hvpSeparation_between_three_four_sigma.1
  · exact hvpSeparation_between_three_four_sigma.2

#print axioms Uroboraeus.Physics.LatticeHVP.latticeHVP_pos
#print axioms Uroboraeus.Physics.LatticeHVP.latticeUncertainty_pos
#print axioms Uroboraeus.Physics.LatticeHVP.dispersiveHVP_eq
#print axioms Uroboraeus.Physics.LatticeHVP.hvpSeparation_eq
#print axioms Uroboraeus.Physics.LatticeHVP.lattice_above_dispersive
#print axioms Uroboraeus.Physics.LatticeHVP.dispersiveInterval_upper
#print axioms Uroboraeus.Physics.LatticeHVP.latticeInterval_lower
#print axioms Uroboraeus.Physics.LatticeHVP.hvp_intervals_disjoint
#print axioms Uroboraeus.Physics.LatticeHVP.combinedHvpSigma_pos
#print axioms Uroboraeus.Physics.LatticeHVP.combinedHvpSigma_gt_68
#print axioms Uroboraeus.Physics.LatticeHVP.combinedHvpSigma_lt_76_5
#print axioms Uroboraeus.Physics.LatticeHVP.hvpSeparation_between_three_four_sigma
#print axioms Uroboraeus.Physics.LatticeHVP.aMuLattice_eq
#print axioms Uroboraeus.Physics.LatticeHVP.sector_roundtrip
#print axioms Uroboraeus.Physics.LatticeHVP.lattice_uplift_eq
#print axioms Uroboraeus.Physics.LatticeHVP.aMuLattice_above_sm
#print axioms Uroboraeus.Physics.LatticeHVP.impliedHVPexp_representative
#print axioms Uroboraeus.Physics.LatticeHVP.implied_lands_in_lattice
#print axioms Uroboraeus.Physics.LatticeHVP.residual_gap_after_lattice
#print axioms Uroboraeus.Physics.LatticeHVP.residual_within_combined_exp
#print axioms Uroboraeus.Physics.LatticeHVP.lattice_prediction_in_exp_interval
#print axioms Uroboraeus.Physics.LatticeHVP.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.LatticeHVP.lattice_hvp_summary

end Uroboraeus.Physics.LatticeHVP

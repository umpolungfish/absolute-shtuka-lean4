import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonG2Experiment

/-!
# The muon g-2 anomaly: the three-way tension

SIC-POVM provenance: catalog `muon_g2_anomaly`
⟨𐑼𐑥𐑩𐑗𐑐𐑧𐑲𐑠𐑻𐑫𐑳𐑷⟩, ouroboricity tier O0/O0,
CL8NK/FP distance 0.8134, CL9NK/EP distance 1.2427.
Promoted atoms: CL8NK/FP `SEQAX`, `ETERNAL_FIXEDPOINT`;
CL9NK/EP `MOAT_CROSS`, `BRIDGE_COMM`, `SEQAX`,
`INFINITE_STITCH`, `MOAT_BRIDGE_TYPE`.

The anomaly is a three-way tension between three values of
`a_mu`: the experiment `116592070.5(114)`, the lattice
prediction `116592039.5`, and the dispersive SM prediction
`116591810(43)`, all in units of 10^-11. This module audits
the three-way ordering: the dispersive value sits below the
lattice value below the experimental central value (SEQAX
ordering), the lattice-equation fixed point is eternal, the
moat between the dispersive and lattice HVP intervals is
crossed, and the generation tensions telescope under the
INFINITE_STITCH.
-/

namespace Uroboraeus.Physics.MuonG2Anomaly

open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Experiment

/-! ## The three values and the SEQAX ordering -/

/-- The dispersive SM prediction value. -/
noncomputable def threeWaySM : ℝ := aMuSM

/-- The lattice recomputed prediction value. -/
noncomputable def threeWayLattice : ℝ := aMuLattice

/-- The experimental central value (Fermilab 2025). -/
noncomputable def threeWayExp : ℝ := fermilab2025.expCentral

theorem threeWayExp_eq : threeWayExp = 116592070.5 := rfl

theorem ordering_sm_lattice : threeWaySM < threeWayLattice :=
  aMuLattice_above_sm

theorem ordering_lattice_exp : threeWayLattice < threeWayExp := by
  unfold threeWayLattice threeWayExp
  rw [aMuLattice_eq]
  norm_num [fermilab2025]

theorem ordering_three_way :
    threeWaySM < threeWayLattice ∧ threeWayLattice < threeWayExp :=
  ⟨ordering_sm_lattice, ordering_lattice_exp⟩

/-- The total span between the dispersive prediction and the
experimental central value. -/
noncomputable def anomalySpan : ℝ := threeWayExp - threeWaySM

theorem anomalySpan_eq : anomalySpan = 260.5 := gap2025_eq

/-- The two gaps telescope: dispersive-to-lattice plus
lattice-to-experimental equals the full anomaly span. -/
theorem gaps_telescope :
    (threeWayLattice - threeWaySM) + (threeWayExp - threeWayLattice) =
      anomalySpan := by
  unfold anomalySpan
  ring

theorem lattice_gap_eq : threeWayLattice - threeWaySM = 229.5 :=
  lattice_uplift_eq

theorem exp_gap_eq : threeWayExp - threeWayLattice = 31 :=
  lattice_below_central2025

/-- The smaller gap is the lattice-to-experimental leg. -/
theorem ordering_gaps : threeWayExp - threeWayLattice <
    threeWayLattice - threeWaySM := by
  rw [exp_gap_eq, lattice_gap_eq]
  norm_num

/-! ## ETERNAL_FIXEDPOINT: persistence of the anomaly -/

/-- The lattice fixed-point map: `x ↦ x + (gap2025 - 31)`
translates the dispersive prediction to the lattice value.
Iterating the map moves further away each step: no iterate
ever returns to the dispersive point. -/
noncomputable def latticeStep (x : ℝ) : ℝ := x + (gap2025 - 31)

theorem latticeStep_pm_eq : latticeStep threeWaySM = threeWayLattice := by
  unfold latticeStep threeWaySM threeWayLattice
  rw [aMuSM_eq, aMuLattice_eq, gap2025_eq]
  norm_num

theorem latticeStep_strict (x : ℝ) : x < latticeStep x := by
  unfold latticeStep
  rw [gap2025_eq]
  linarith

/-- ETERNAL_FIXEDPOINT: every iterate of the lattice step lies
strictly above the dispersive value; by induction the anomaly
never closes under iteration. -/
theorem eternal_fixed_point (n : ℕ) :
    threeWaySM < latticeStep^[n + 1] threeWaySM := by
  induction n with
  | zero =>
    rw [Function.iterate_one, latticeStep_pm_eq]
    exact ordering_sm_lattice
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hlt := latticeStep_strict (latticeStep^[k + 1] threeWaySM)
    linarith [ih, hlt]

/-- The first iterate lands exactly on the lattice value. -/
theorem eternal_first_lands :
    latticeStep^[1] threeWaySM = threeWayLattice := by
  simp [latticeStep_pm_eq]

/-! ## MOAT_CROSS: the crossing between the values -/

/-- The moat-crossing witness between the dispersive and
lattice HVP intervals: a point that is inside neither
interval, setting the two determinations apart. -/
noncomputable def moatWitness : ℝ := 6950

theorem moatWitness_below_lattice :
    ∀ y : ℝ, y ∈ latticeInterval → moatWitness < y := by
  intro y hy
  obtain ⟨hylo, -⟩ := hy
  have h2 : latticeHVP - latticeUncertainty = 7020 := latticeInterval_lower
  unfold moatWitness at *
  linarith [hylo, h2]

theorem moatWitness_above_dispersive :
    ∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness := by
  intro x hx
  obtain ⟨-, hxhi⟩ := hx
  have h1 : dispersiveHVP + sectorUncertainty .HVP = 6885.5 :=
    dispersiveInterval_upper
  unfold moatWitness at *
  linarith [hxhi, h1]

/-- MOAT_CROSS as a separation statement: every dispersive
HVP value lies strictly below the witness, which lies
strictly below every lattice HVP value. -/
theorem moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  ⟨moatWitness_above_dispersive, moatWitness_below_lattice⟩

/-! ## MOAT_BRIDGE_TYPE: disjoint moat, crossed bridge -/

/-- The lattice prediction lies inside the 2025 experimental
interval (bridge face), reused from the experiment module. -/
theorem bridge_lattice_in_exp2025 :
    aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
      fermilab2025.expUncertainty)
      (fermilab2025.expCentral + fermilab2025.expUncertainty) :=
  lattice_prediction_in_2025_interval

/-- The dispersive prediction lies outside the 2025
experimental interval: below its lower edge (moat face). -/
theorem moat_sm_below_exp2025 :
    aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty := by
  rw [aMuSM_eq]
  unfold fermilab2025
  norm_num

/-- The moat/bridge split: the dispersive value is excluded
from the experimental interval while the lattice value is
inside it. -/
theorem moat_bridge_type :
    (aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty) ∧
      (aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
        fermilab2025.expUncertainty)
        (fermilab2025.expCentral + fermilab2025.expUncertainty)) :=
  ⟨moat_sm_below_exp2025, lattice_prediction_in_2025_interval⟩

/-! ## INFINITE_STITCH: the telescoping generation tensions -/

/-- The sum of the first `n` generation gaps telescopes:
each partial stitch of the three-way ordering adds the next
leg. -/
theorem generation_stitch (n : ℕ) :
    threeWaySM + n * (threeWayLattice - threeWaySM) +
      n * (threeWayExp - threeWayLattice) =
      threeWaySM + n * anomalySpan := by
  unfold anomalySpan
  ring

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

/-- Capstone: the full muon g−2 anomaly decomposition for
`muon_g2_anomaly`: the SEQAX three-way ordering (dispersive
below lattice below experiment); the ETERNAL_FIXEDPOINT
non-recovery of the dispersive value under lattice iteration;
the MOAT_CROSS witness at 6950 separating the disjoint
dispersive and lattice HVP intervals; the MOAT_BRIDGE_TYPE
split (dispersive value below the experimental interval,
lattice value inside it); the INFINITE_STITCH telescoping of
the two gaps into the 260.5 span; and the BRIDGE_COMM
commutator witness. -/
theorem muon_g2_anomaly_summary :
    threeWaySM < threeWayLattice ∧ threeWayLattice < threeWayExp ∧
    anomalySpan = 260.5 ∧
    (threeWayLattice - threeWaySM) +
      (threeWayExp - threeWayLattice) = anomalySpan ∧
    threeWayLattice - threeWaySM = 229.5 ∧
    threeWayExp - threeWayLattice = 31 ∧
    threeWayExp - threeWayLattice < threeWayLattice - threeWaySM ∧
    (∀ n : ℕ, threeWaySM < latticeStep^[n + 1] threeWaySM) ∧
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
    (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) ∧
    (aMuSM < fermilab2025.expCentral - fermilab2025.expUncertainty) ∧
    (aMuLattice ∈ Set.Icc (fermilab2025.expCentral -
      fermilab2025.expUncertainty)
      (fermilab2025.expCentral + fermilab2025.expUncertainty)) ∧
    (∀ n : ℕ, threeWaySM + n * (threeWayLattice - threeWaySM) +
      n * (threeWayExp - threeWayLattice) =
      threeWaySM + n * anomalySpan) ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 := by
  refine ⟨ordering_sm_lattice, ordering_lattice_exp, anomalySpan_eq,
    gaps_telescope, lattice_gap_eq, exp_gap_eq, ordering_gaps,
    eternal_fixed_point, moatWitness_above_dispersive,
    moatWitness_below_lattice, moat_sm_below_exp2025,
    lattice_prediction_in_2025_interval, generation_stitch,
    bridge_commutator_ne_zero⟩

#print axioms Uroboraeus.Physics.MuonG2Anomaly.ordering_sm_lattice
#print axioms Uroboraeus.Physics.MuonG2Anomaly.ordering_lattice_exp
#print axioms Uroboraeus.Physics.MuonG2Anomaly.ordering_three_way
#print axioms Uroboraeus.Physics.MuonG2Anomaly.anomalySpan_eq
#print axioms Uroboraeus.Physics.MuonG2Anomaly.gaps_telescope
#print axioms Uroboraeus.Physics.MuonG2Anomaly.lattice_gap_eq
#print axioms Uroboraeus.Physics.MuonG2Anomaly.exp_gap_eq
#print axioms Uroboraeus.Physics.MuonG2Anomaly.ordering_gaps
#print axioms Uroboraeus.Physics.MuonG2Anomaly.latticeStep_pm_eq
#print axioms Uroboraeus.Physics.MuonG2Anomaly.latticeStep_strict
#print axioms Uroboraeus.Physics.MuonG2Anomaly.eternal_fixed_point
#print axioms Uroboraeus.Physics.MuonG2Anomaly.eternal_first_lands
#print axioms Uroboraeus.Physics.MuonG2Anomaly.moatWitness_below_lattice
#print axioms Uroboraeus.Physics.MuonG2Anomaly.moatWitness_above_dispersive
#print axioms Uroboraeus.Physics.MuonG2Anomaly.moat_cross
#print axioms Uroboraeus.Physics.MuonG2Anomaly.bridge_lattice_in_exp2025
#print axioms Uroboraeus.Physics.MuonG2Anomaly.moat_sm_below_exp2025
#print axioms Uroboraeus.Physics.MuonG2Anomaly.moat_bridge_type
#print axioms Uroboraeus.Physics.MuonG2Anomaly.generation_stitch
#print axioms Uroboraeus.Physics.MuonG2Anomaly.bridge_commutator_ne_zero
#print axioms Uroboraeus.Physics.MuonG2Anomaly.muon_g2_anomaly_summary

end Uroboraeus.Physics.MuonG2Anomaly

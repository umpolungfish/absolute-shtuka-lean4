/-
UroboraeusStrongCoupling: the QCD interaction strength alpha_s
at the Z-boson mass scale.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑼𐑥𐑩𐑗𐑐𐑪𐑲𐑝⊙𐑫𐑙𐑷⟩,
tier O1/O1, FP distance 1.4594, EP distance 1.3272. FP promotes
PHI_C and ETERNAL_FIXEDPOINT. EP promotes MOAT_CROSS,
BRIDGE_COMM, INFINITE_EXT, STITCH_3, PHI_C, and INFINITE_STITCH.

Finding: the sealed criticality axis carries PHI_C on both
faces, the eternal chirality promotes the fixed-point tower on
the fixed-point face and the infinite stitch on the exceptional
face, and the moderate kinetics axis additionally brings
INFINITE_EXT there. The crossing topology brings MOAT_CROSS
only on the exceptional face.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusVacuumEnergy

namespace Uroboraeus.Physics.StrongCoupling

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.VacuumEnergy
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The strong coupling at the Z scale: 118/1000 = 0.118. -/
def strongCoupling : ℚ := 118 / 1000

theorem sc_value : strongCoupling = 118 / 1000 := rfl

theorem sc_pos : 0 < strongCoupling := by norm_num [strongCoupling]

theorem sc_below_one : strongCoupling < 1 := by norm_num [strongCoupling]

/-- PHI_C: the coupling coordinate is a fixed point of the
square root round trip. -/
theorem sc_phi_c :
    Real.sqrt ((strongCoupling : ℝ) ^ 2) = (strongCoupling : ℝ) := by
  apply Real.sqrt_sq
  norm_num [strongCoupling]

/-- ETERNAL_FIXEDPOINT (fixed-point face): the rank tower is
unbounded, for every rank a strictly larger rank exists. -/
theorem sc_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- MOAT_CROSS (exceptional face): the dispersive and lattice
intervals are separated by the witness. -/
theorem sc_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  moat_cross_witness

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem sc_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  ve_bridge_commutator

/-- INFINITE_STITCH (exceptional face): at every depth there
is a strictly larger rank whose loop scale does not vanish. -/
theorem sc_infinite_ext (n : ℕ) : loopScale n ≠ 0 :=
  ne_of_gt (loopScale_pos n)

/-- STITCH_3 (exceptional face): the three-generation stitch. -/
theorem sc_stitch :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem sc_infinite_stitch : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, sc_infinite_ext (n + 1)⟩

theorem sc_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

theorem strong_coupling_summary : strongCoupling = 118 / 1000
    ∧ 0 < strongCoupling
    ∧ strongCoupling < 1
    ∧ Real.sqrt ((strongCoupling : ℝ) ^ 2) = (strongCoupling : ℝ)
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k)
    ∧ ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y))
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0)
    ∧ referenceMassSq 1 = 1 :=
  ⟨sc_value, sc_pos, sc_below_one, sc_phi_c, sc_eternal_fixedpoint,
    sc_moat_cross, sc_bridge_commutator, sc_stitch, sc_infinite_stitch,
    sc_reference_one⟩

end Uroboraeus.Physics.StrongCoupling

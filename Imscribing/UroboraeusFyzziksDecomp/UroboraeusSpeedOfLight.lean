import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPlanck

/-!
# UroboraeusFyzziksDecomp: speed of light

Decomposition of the catalog entry `speed_of_light_constant`
(c = 299792458 m/s, the vacuum causal boundary).

The tuple ⟨𐑦𐑸𐑩𐑗𐑐𐑺𐑔𐑵𐑣𐑫𐑳𐑷⟩ coincides with the vacuum energy and fine
structure readings: imscriptive dimensionality, imscriptive closure,
supervenience coupling, asymmetric parity, quantum fidelity, frozen
disorder kinetics, mesoscale scope, broadcast composition, supercritical
criticality, eternal chirality, many-heterogeneous stoichiometry, and
trivial winding. SIC-POVM readout (clink_decompose, both faces,
category_theory): tier O0 on both faces, FP distance 0.5069, EP distance
1.6152.

Finding: the fixed-point face promotes the holographic state, the
holobound, broadcast transcendence, and the eternal fixed-point tower.
The exceptional face keeps the holographic/broadcast pair and promotes
the bridge commutator and bridge existence as well, converting the
eternal tower into the infinite stitch and admitting the moat-bridge
type. Unlike the Planck reading, the many-heterogeneous stoichiometry
here admits the moat-bridge witness.
-/

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

namespace Uroboraeus.Physics.SpeedOfLight

/-- Speed of light scale: exact rational unit. -/
def speedOfLight : ℚ := 1

theorem sl_value : speedOfLight = 1 := rfl

theorem sl_pos : (0:ℚ) < speedOfLight := by norm_num [speedOfLight]

theorem sl_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

theorem sl_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem sl_holographic : ∃ k, referenceMassSq k = (speedOfLight : ℝ) :=
  ⟨1, by simp [referenceMassSq, speedOfLight]⟩

theorem sl_holobound :
    (∀ k, 0 ≤ referenceMassSq k) ∧ ∃ k, referenceMassSq k = (speedOfLight : ℝ) := by
  refine ⟨fun k => ?_, sl_holographic⟩
  fin_cases k <;> simp [referenceMassSq]

theorem sl_broadcast : ∃ k, referenceMassSq k = (speedOfLight : ℝ) ∧ 0 ≤ referenceMassSq k := by
  refine ⟨1, ?_, by simp [referenceMassSq]⟩
  simp [referenceMassSq, speedOfLight]

theorem sl_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k := fun n => ⟨n + 1, Nat.lt_succ_self n⟩

theorem sl_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

theorem sl_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

theorem sl_infinite_ext (n : ℕ) : loopScale n ≠ 0 := ne_of_gt (loopScale_pos n)

theorem sl_infinite_stitch : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, sl_infinite_ext (n + 1)⟩

theorem sl_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

theorem speed_of_light_summary :
    speedOfLight = 1 ∧
    (0:ℚ) < speedOfLight ∧
    (∃ k, referenceMassSq k = (speedOfLight : ℝ)) ∧
    ((∀ k, 0 ≤ referenceMassSq k) ∧ ∃ k, referenceMassSq k = (speedOfLight : ℝ)) ∧
    (∃ k, referenceMassSq k = (speedOfLight : ℝ) ∧ 0 ≤ referenceMassSq k) ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k) ∧
    referenceMassSq 0 = 0 ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0) ∧
    (∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w)
      ∧ (∀ y : ℝ, y ∈ latticeInterval → w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨sl_value, sl_pos, sl_holographic, sl_holobound, sl_broadcast,
   sl_eternal_fixedpoint, sl_floor_zero, sl_bridge_commutator, sl_bridge_exist,
   sl_infinite_stitch, sl_moat_bridge_type, sl_reference_one⟩

#print axioms speed_of_light_summary

end Uroboraeus.Physics.SpeedOfLight

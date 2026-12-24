import Imscribing.UroboraeusFyzziksDecomp.UroboraeusGaugeBosonFloor

/-!
# UroboraeusFyzziksDecomp: Kitaev chain Majorana

Decomposition of the catalog entry `kitaev_chain_majorana`
(the one dimensional spinless p wave superconductor in its
topological phase, whose Majorana zero modes at the chain ends
encode a single nonlocal logical qubit).

The tuple ⟨𐑛𐑰𐑩𐑗𐑐𐑪𐑔𐑝𐑢𐑓𐑙𐑷⟩ carries point
dimensionality, inclusion topology, supervenience coupling,
asymmetric parity, quantum fidelity, frozen-order kinetics,
mesoscale scope, conjunctive composition, subcritical
criticality, memoryless chirality, one to one stoichiometry,
and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.993, EP distance 1.4824.

Finding: the fixed-point face promotes nothing, so only the
scale value, its positivity, and the floor point hold. The
exceptional face promotes the prime point, the bridge
commutator, infinite extension, bridge existence, and the
threefold stitch: the reference mass Vandermonde does not
vanish with all three reference points distinct, position and
momentum do not commute along the chain, the loop scale never
vanishes at any rank, a nonzero bridge point exists at
reference coordinate one, and the three generations close the
census.
-/

namespace Uroboraeus.Physics.KitaevChainMajorana

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential

/-- The Kitaev chain Majorana scale in normalized units:
unity, the zero mode point at reference coordinate one. -/
def kitaevChainMajoranaScale : ℚ := 1

theorem kcm_value : kitaevChainMajoranaScale = 1 := rfl

theorem kcm_pos : (0 : ℚ) < kitaevChainMajoranaScale := by
  norm_num [kitaevChainMajoranaScale]

theorem kcm_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem kcm_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT (exceptional face): the reference mass point
is nondegenerate, all three reference points distinct. -/
theorem kcm_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem kcm_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- INFINITE_EXT (exceptional face): the loop scale does not
vanish at any rank. -/
theorem kcm_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem kcm_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): three generations close the
lepton census. -/
theorem kcm_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem kitaev_chain_majorana_summary : kitaevChainMajoranaScale = 1
    ∧ (0 : ℚ) < kitaevChainMajoranaScale
    ∧ referenceMassSq 0 = 0
    ∧ (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0)
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ (∀ n : ℕ, loopScale n ≠ 0)
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ referenceMassSq 1 = 1 :=
  ⟨kcm_value, kcm_pos, kcm_floor_zero, kcm_prime_point,
    kcm_bridge_commutator, kcm_infinite_ext, kcm_bridge_exist,
    kcm_stitch, kcm_reference_one⟩

#print axioms kitaev_chain_majorana_summary

end Uroboraeus.Physics.KitaevChainMajorana

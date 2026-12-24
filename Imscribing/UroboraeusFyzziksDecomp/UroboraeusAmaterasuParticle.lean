import Imscribing.UroboraeusFyzziksDecomp.UroboraeusGenericAstrophysicalSource

/-!
# UroboraeusFyzziksDecomp: Amaterasu particle

Decomposition of the catalog entry `amaterasu_particle`
(the Amaterasu particle, an ultra-high-energy cosmic ray at
roughly 240 EeV, the second most energetic cosmic ray ever
detected).

The tuple ⟨𐑼𐑡𐑩𐑗𐑐𐑘𐑲𐑠𐑣𐑓𐑙𐑷⟩ carries triangle
dimensionality, network topology, supervenience coupling,
asymmetric parity, quantum fidelity, frozen-disorder
kinetics, maximal scope, sequential composition, supercritical
criticality, memoryless chirality, one-to-one stoichiometry,
and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.7954, EP distance 1.9598.

Finding: the fixed-point face promotes the sequential axis
alone: the two-step loop advances as the initial scale times
the squared Schwinger term, so the arrival runs along a
one-way sequential flow. The exceptional face keeps the
sequential axis and adds the bridge commutator: position and
momentum do not commute on the arrival trajectory.
-/

namespace Uroboraeus.Physics.AmaterasuParticle

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck

/-- The Amaterasu particle scale in normalized units: unity,
the second-highest arrival at reference coordinate one. -/
def amaterasuScale : ℚ := 1

theorem ama_value : amaterasuScale = 1 := rfl

theorem ama_pos : (0 : ℚ) < amaterasuScale := by
  norm_num [amaterasuScale]

theorem ama_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem ama_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- SEQAX (both faces): the two-step loop advance is the
initial loop scale times the squared Schwinger term. -/
theorem ama_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem ama_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

theorem amaterasu_particle_summary : amaterasuScale = 1
    ∧ (0 : ℚ) < amaterasuScale
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ referenceMassSq 0 = 0
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ referenceMassSq 1 = 1 :=
  ⟨ama_value, ama_pos, ama_seqax, ama_floor_zero,
    ama_bridge_commutator, ama_reference_one⟩

#print axioms amaterasu_particle_summary

end Uroboraeus.Physics.AmaterasuParticle

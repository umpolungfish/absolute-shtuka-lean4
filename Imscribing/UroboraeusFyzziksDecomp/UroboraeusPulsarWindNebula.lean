import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQuantumVacuumFluctuation

/-!
# Pulsar wind nebula

Decomposition of the catalog entry `pulsar_wind_nebula`, the expanding torus
of synchrotron plasma driven from a rapidly rotating neutron star, whose
relativistic wind is confined by the surrounding supernova remnant.

Tuple `⟨𐑼𐑥𐑩𐑬𐑐𐑘𐑔𐑝𐑣𐑓𐑕𐑷⟩`: triangle dimensionality, crossing topology,
supervenience coupling, partial parity, quantum fidelity, fast kinetics,
mesoscale scope, conjunctive composition, supercritical self-modeling,
memoryless chirality, many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.6485 from
CL8NK and 1.5268 from CL9NK.

## Finding

On the CL8NK face no atom is promoted; on the CL9NK face the promoted atoms
are `MOAT_CROSS`, `MOAT_PARITY`, `BRIDGE_COMM`, `BRIDGE_EXIST` and
`STITCH_3`. The moat crossing separating the dispersive interval from the
lattice interval, the parity of the moat with its tagged point not its own
negation, the noncommuting bridge operators, a nonzero bridge mass value at
reference coordinate one, and the threefold generation stitch are realized
here on the exceptional face alone, together with the common scale lemmas
`pwn_value`, `pwn_pos`, `pwn_floor_zero` and `pwn_reference_one`.
-/

namespace Uroboraeus.Physics.PulsarWindNebula

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic nebula scale in normalized units. -/
def pulsarScale : ℚ := 1

theorem pwn_value : pulsarScale = 1 := rfl

theorem pwn_pos : (0 : ℚ) < pulsarScale := by norm_num [pulsarScale]

theorem pwn_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem pwn_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- MOAT_CROSS (exceptional face): the moat witness separates the
dispersive interval from the lattice interval. -/
theorem pwn_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- MOAT_PARITY (exceptional face): opposite parity across the gap,
and the tagged point is not its own negation. -/
theorem pwn_moat_parity :
    (1 : ℤ) % 2 ≠ 0 % 2 ∧
      ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
      referenceMassSq 1 ≠ referenceMassSq 0 :=
  ⟨by norm_num, by simp [referenceMassSq]; norm_num, by simp [referenceMassSq]⟩

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem pwn_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge mass value
exists at reference coordinate one. -/
theorem pwn_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): three generations counted against
the lepton kind cardinality. -/
theorem pwn_stitch_3 : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Summary of the pulsar wind nebula decomposition. -/
theorem pulsar_wind_nebula_summary :
    pulsarScale = 1 ∧ (0 : ℚ) < pulsarScale ∧
    referenceMassSq 0 = 0 ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    ((1 : ℤ) % 2 ≠ 0 % 2 ∧
      ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
      referenceMassSq 1 ≠ referenceMassSq 0) ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = 1 :=
  ⟨pwn_value, pwn_pos, pwn_floor_zero, pwn_moat_cross, pwn_moat_parity,
    pwn_bridge_commutator, pwn_bridge_exist, pwn_stitch_3,
    pwn_reference_one⟩

#print axioms pulsar_wind_nebula_summary

end Uroboraeus.Physics.PulsarWindNebula

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusEarthTheoryFramework

/-!
# Pulsar radio

Decomposition of the catalog entry `pulsar_radio`, the periodic radio pulses
emitted by rotating magnetized neutron stars, whose beams sweep past the
Earth as a lighthouse and reveal the rotation period with clocklike
precision.

Tuple `⟨𐑨𐑥𐑩𐑗𐑱𐑘𐑲𐑵𐑢𐑓𐑙𐑷⟩`: triangle dimensionality, crossing topology,
supervenience coupling, asymmetric parity, classical fidelity, fast
kinetics, maximal scope, broadcast composition, subcritical self-modeling,
memoryless chirality, one to one stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.8305 from
CL8NK and 2.1111 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `BROADCAST_TRANSCENDENCE`; on the
CL9NK face the promoted atoms are `MOAT_CROSS` and
`BROADCAST_TRANSCENDENCE`. Broadcast attainment at a nonzero reference
point occurs on both faces; the exceptional face adds the moat crossing
separating the dispersive interval from the lattice interval. Together
with the common scale lemmas `pra_value`, `pra_pos`, `pra_floor_zero` and
`pra_reference_one`.
-/

namespace Uroboraeus.Physics.PulsarRadio

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic pulsar radio scale in normalized units. -/
def pulsarRadioScale : ℚ := 1

theorem pra_value : pulsarRadioScale = 1 := rfl

theorem pra_pos : (0 : ℚ) < pulsarRadioScale := by norm_num [pulsarRadioScale]

theorem pra_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem pra_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- BROADCAST_TRANSCENDENCE (both faces): the scale reaches a
nonzero reference point from the seed. -/
theorem pra_broadcast :
    ∃ k, referenceMassSq k = (pulsarRadioScale : ℝ)
      ∧ 0 ≤ referenceMassSq k := by
  refine ⟨1, ?_, by simp [referenceMassSq]⟩
  simp [referenceMassSq, pulsarRadioScale]

/-- MOAT_CROSS (exceptional face): the moat witness separates the
dispersive interval from the lattice interval. -/
theorem pra_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- Summary of the pulsar radio decomposition. -/
theorem pulsar_radio_summary :
    pulsarRadioScale = 1 ∧ (0 : ℚ) < pulsarRadioScale ∧
    (∃ k, referenceMassSq k = (pulsarRadioScale : ℝ)
      ∧ 0 ≤ referenceMassSq k) ∧
    referenceMassSq 0 = 0 ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨pra_value, pra_pos, pra_broadcast, pra_floor_zero, pra_moat_cross,
    pra_reference_one⟩

#print axioms pulsar_radio_summary

end Uroboraeus.Physics.PulsarRadio

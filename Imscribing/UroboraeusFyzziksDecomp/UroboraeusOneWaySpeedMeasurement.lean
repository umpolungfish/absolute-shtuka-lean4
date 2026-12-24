import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMagneticMonopole

/-!
# One-way speed measurement

Decomposition of the catalog entry `one_way_speed_measurement`, the
definitional barrier facing any measurement of the one-way speed of light,
which requires synchronized distant clocks and so falls back on the
conventional round-trip speed.

Tuple `⟨𐑼𐑥𐑩𐑗𐑱𐑤𐑲𐑠𐑢𐑒𐑙𐑷⟩`: triangle dimensionality, crossing topology,
supervenience coupling, asymmetric parity, classical fidelity, moderate
kinetics, maximal scope, sequential composition, subcritical self-modeling,
one-step chirality, one to one stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.5926 from
CL8NK and 1.8806 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `SEQAX`; on the CL9NK face the
promoted atoms are `MOAT_CROSS` and `SEQAX`. The sequential two-step loop
identity occurs on both faces; the exceptional face adds the moat crossing
separating the dispersive interval from the lattice interval. Together
with the common scale lemmas `ow_value`, `ow_pos`, `ow_floor_zero` and
`ow_reference_one`.
-/

namespace Uroboraeus.Physics.OneWaySpeedMeasurement

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic one-way speed scale in normalized units. -/
def oneWayScale : ℚ := 1

theorem ow_value : oneWayScale = 1 := rfl

theorem ow_pos : (0 : ℚ) < oneWayScale := by norm_num [oneWayScale]

theorem ow_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem ow_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- SEQAX (both faces): sequential two-step identity of the loop kernel. -/
theorem ow_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- MOAT_CROSS (exceptional face): the moat witness separates the
dispersive interval from the lattice interval. -/
theorem ow_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- Summary of the one-way speed measurement decomposition. -/
theorem one_way_speed_measurement_summary :
    oneWayScale = 1 ∧ (0 : ℚ) < oneWayScale ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
    referenceMassSq 0 = 0 ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨ow_value, ow_pos, ow_seqax, ow_floor_zero, ow_moat_cross,
    ow_reference_one⟩

#print axioms one_way_speed_measurement_summary

end Uroboraeus.Physics.OneWaySpeedMeasurement

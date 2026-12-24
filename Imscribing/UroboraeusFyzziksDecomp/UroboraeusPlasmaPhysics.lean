import Imscribing.UroboraeusFyzziksDecomp.UroboraeusReevesMassFromFrequency

/-!
# Plasma physics

Decomposition of the catalog entry `plasma_physics`, the study of ionized
gases whose charged constituents couple collectively through electromagnetic
fields, producing screening, plasma oscillations, and confinement phenomena
absent in neutral matter.

Tuple `⟨𐑛𐑥𐑩𐑗𐑱𐑧𐑔𐑠𐑮𐑖𐑳𐑷⟩`: wedge dimensionality, crossing topology,
supervenience coupling, asymmetric parity, classical fidelity, slow kinetics,
mesoscale scope, sequential composition, complex-plane criticality,
two-step chirality, many heterogeneous stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O1 on both faces, distance 1.413 from
CL8NK and 1.3127 from CL9NK.

## Finding

On the CL8NK face the promoted atoms are `SEQAX` and `TEMPD2`; on the CL9NK
face they are `PRIME_POINT`, `MOAT_CROSS`, `BRIDGE_EXIST`, `SEQAX`,
`TEMPD2` and `MOAT_BRIDGE_TYPE`. The sequential two-step loop identity and
the nonvanishing two-step loop factor occur on both faces; the exceptional
face adds the Vandermonde prime point of the reference spectrum, the moat
crossing, bridge existence at reference coordinate one, and the moat bridge
type separating the dispersive interval from the lattice interval. Together
with the common scale lemmas `pla_value`, `pla_pos`, `pla_floor_zero` and
`pla_reference_one`.
-/

namespace Uroboraeus.Physics.PlasmaPhysics

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic plasma scale in normalized units. -/
def plasmaScale : ℚ := 1

theorem pla_value : plasmaScale = 1 := rfl

theorem pla_pos : (0 : ℚ) < plasmaScale := by norm_num [plasmaScale]

theorem pla_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem pla_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- SEQAX (both faces): sequential two-step identity of the loop kernel. -/
theorem pla_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- TEMPD2 (both faces): the two-step loop factor does not vanish. -/
theorem pla_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- PRIME_POINT (exceptional face): the reference spectrum has
nonzero mass Vandermonde and pairwise distinct values. -/
theorem pla_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- MOAT_CROSS (exceptional face): the moat witness separates the
dispersive interval from the lattice interval. -/
theorem pla_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge mass value
exists at reference coordinate one. -/
theorem pla_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- MOAT_BRIDGE_TYPE (exceptional face): a bridge point separates
the dispersive interval from the lattice interval. -/
theorem pla_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Summary of the plasma physics decomposition. -/
theorem plasma_physics_summary :
    plasmaScale = 1 ∧ (0 : ℚ) < plasmaScale ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
    schwingerTerm ^ 2 ≠ 0 ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0) ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness)
      ∧ (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨pla_value, pla_pos, pla_seqax, pla_tempd2, pla_floor_zero,
    pla_prime_point, pla_moat_cross, pla_bridge_exist,
    pla_moat_bridge_type, pla_reference_one⟩

#print axioms plasma_physics_summary

end Uroboraeus.Physics.PlasmaPhysics

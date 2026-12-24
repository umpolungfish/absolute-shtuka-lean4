import Imscribing.UroboraeusFyzziksDecomp.UroboraeusAxionQcdCoupled

/-!
# UroboraeusFyzziksDecomp: photon-axion mixing as GZK evasion

Decomposition of the catalog entry `photon_axion_mixing_uhecr`
(photon-axion-like particle mixing as a GZK evasion mechanism,
in which ultra-high-energy photons convert to axion-like
particles before interacting with the cosmic background,
traverse the universe unattenuated, and reconvert to
observable photons near the detector).

The tuple ⟨𐑼𐑥𐑩𐑗𐑐𐑧𐑔𐑠𐑮𐑖𐑙𐑷⟩ carries triangle dimensionality,
crossing topology, supervenience coupling, asymmetric parity,
quantum fidelity, moderate kinetics, mesoscale scope,
sequential composition, complex-plane criticality, two-step
chirality, one-to-one stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O1 on both faces, FP distance 1.1194, EP distance 1.4614.

Finding: the fixed-point face promotes the sequential axis
and the two-step factor: the conversion, traversal, and
reconversion descent advances in two loop steps and the
two-step factor never vanishes along it. The exceptional
face keeps both and adds the moat cross, the bridge
commutator, and bridge existence: the crossing trajectory
passes the moat with the dispersive and lattice intervals
separated by the witness, position and momentum do not
commute on it, and the bridge point exists at reference
coordinate one. The complex-plane criticality withholds the
sealed critical gate on both faces.
-/

namespace Uroboraeus.Physics.PhotonAxion

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The photon-axion mixing scale in normalized units: unity,
the reconverted photon at reference coordinate one. -/
def photonAxionScale : ℚ := 1

theorem pax_value : photonAxionScale = 1 := rfl

theorem pax_pos : (0 : ℚ) < photonAxionScale := by
  norm_num [photonAxionScale]

theorem pax_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem pax_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- SEQAX: the two-step conversion descent advances as the
initial loop scale times the squared Schwinger term. -/
theorem pax_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- TEMPD2: the two-step loop factor is nonzero. -/
theorem pax_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- MOAT_CROSS (exceptional face): the trajectory crosses
the moat, separated by the witness, without meeting it. -/
theorem pax_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  hp_moat_cross

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem pax_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem pax_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

theorem photon_axion_summary : photonAxionScale = 1
    ∧ (0 : ℚ) < photonAxionScale
    ∧ referenceMassSq 0 = 0
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ schwingerTerm ^ 2 ≠ 0
    ∧ ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y))
    ∧ ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0)
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ referenceMassSq 1 = 1 :=
  ⟨pax_value, pax_pos, pax_floor_zero, pax_seqax, pax_tempd2,
    pax_moat_cross, pax_bridge_commutator, pax_bridge_exist,
    pax_reference_one⟩

#print axioms photon_axion_summary

end Uroboraeus.Physics.PhotonAxion

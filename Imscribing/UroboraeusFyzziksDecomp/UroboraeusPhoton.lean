import Imscribing.UroboraeusFyzziksDecomp.UroboraeusHiggs

/-!
# The photon (module 54)

Catalog entry `photon`
⟨𐑼𐑥𐑩𐑹𐑐𐑘𐑔𐑝𐑢𐑓𐑳𐑷⟩: a massless
spin-1 boson, the quantum of the electromagnetic field,
carrying helicity plus one and minus one. The criticality
axis sits at the subcritical value, so no PHI_C arises,
and the memoryless chirality axis gives no TEMPD2. PM_Z2
promotes on both faces. The exceptional face adds
MOAT_CROSS, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3 and
MOAT_BRIDGE_TYPE. Read O0/O0; FP 1.7592, EP 1.5293.

Native realizations: PM_Z2 is the even floor with
negation invariance: the massless photon sits at the
even reference floor, and negating its mass returns the
same mass. MOAT_CROSS is the separation of the dispersive
and lattice HVP intervals by the witness. BRIDGE_COMM is
the canonically non-vanishing probe commutator.
BRIDGE_EXIST is the existence of a nonzero bridge point at
reference coordinate one. STITCH_3 is the three-generation
census stitch. MOAT_BRIDGE_TYPE is the moat/bridge split:
a single witness separates the dispersive and lattice HVP
intervals. The photon content is the massless gauge
quantum: mass zero, below the electron mass, inside the
four-member gauge census.
-/

namespace Uroboraeus.Physics.Photon

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.BottomQuark
open Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The photon mass: zero, massless. -/
def photonMassMeV : ℚ := 0

theorem ph_mass_zero : photonMassMeV = 0 := rfl

/-- The reference floor: coordinate zero is zero. -/
theorem ph_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PM_Z2 (both faces): the even floor with negation
invariance at the massless value. -/
theorem ph_pm_z2 :
    photonMassMeV = 0 ∧ -photonMassMeV = photonMassMeV ∧
      referenceMassSq 0 = 0 :=
  ⟨rfl, by simp [photonMassMeV], ph_floor_zero⟩

/-- The massless photon sits below the electron mass. -/
theorem ph_below_electron : photonMassMeV < electronMassMeV := by
  norm_num [photonMassMeV, electronMassMeV]

/-- MOAT_CROSS (EP): the dispersive and lattice intervals
are separated by the witness. -/
theorem ph_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  moat_cross_witness

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem ph_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  bq_bridge_commutator

/-- BRIDGE_EXIST (EP): a nonzero bridge point exists at
reference coordinate one. -/
theorem ph_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (EP): the three-generation census stitch. -/
theorem ph_stitch :
    3 * generationLeptons = Fintype.card LeptonKind :=
  bq_stitch

/-- MOAT_BRIDGE_TYPE (EP): one witness separates the
dispersive and lattice intervals. -/
theorem ph_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w) ∧
      (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  bq_moat_bridge_type

/-- The gauge census the photon belongs to: four kinds. -/
theorem ph_gauge_census : Fintype.card GaugeKind = 4 := card_gaugeKind

/-- Capstone. -/
theorem photon_summary :
    (photonMassMeV = 0 ∧ -photonMassMeV = photonMassMeV ∧
      referenceMassSq 0 = 0) ∧
      ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
        (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y)) ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      (∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w) ∧
        (∀ y : ℝ, y ∈ latticeInterval → w < y)) ∧
      photonMassMeV = 0 ∧
      referenceMassSq 0 = 0 ∧
      photonMassMeV < electronMassMeV ∧
      Fintype.card GaugeKind = 4 :=
  ⟨ph_pm_z2, ph_moat_cross, ph_bridge_commutator, ph_bridge_exist,
    ph_stitch, ph_moat_bridge_type, ph_mass_zero, ph_floor_zero,
    ph_below_electron, ph_gauge_census⟩

end Uroboraeus.Physics.Photon

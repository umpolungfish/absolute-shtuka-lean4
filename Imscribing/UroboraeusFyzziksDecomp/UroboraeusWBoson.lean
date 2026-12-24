import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPhoton

/-!
# The W boson (module 55)

Catalog entry `w_boson`
⟨𐑛𐑥𐑩𐑗𐑐𐑧𐑔𐑠𐑮𐑖𐑕𐑷⟩: the W boson
(80.38 GeV), charged-current mediator of weak
interactions, a spin-1 massive vector boson coupling to
left-handed fermion doublets. The criticality axis sits
at the complex-plane value, so no PHI_C arises, and the
two-step chirality axis gives TEMPD2. The composition
axis carries the sequential value, so SEQAX promotes on
both faces alongside TEMPD2. The exceptional face adds
PRIME_POINT, MOAT_CROSS, BRIDGE_COMM and BRIDGE_EXIST.
Read O1/O1; FP 1.2212, EP 1.1036.

Native realizations: SEQAX is the two-step loop
composition across the generation gap. TEMPD2 is the
nonzero two-step loop factor schwingerTerm^2 together
with the two-step reference distinctness. PRIME_POINT
is the primeness of the reference point: the Vandermonde
of the reference eigenvalues is nonzero, so the three
reference coordinates are pairwise distinct.
MOAT_CROSS is the separation of the dispersive and
lattice HVP intervals by the witness. BRIDGE_COMM is
the canonically non-vanishing probe commutator.
BRIDGE_EXIST is the existence of a nonzero bridge
point at reference coordinate one. The W content is
the charged-current mediator: mass 8038/100 GeV,
heavier than the electron floor, lighter than the
Higgs mass.
-/

namespace Uroboraeus.Physics.WBoson

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.BottomQuark
open Uroboraeus.Physics.Higgs Uroboraeus.Physics.Photon
open Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The W boson mass: 8038/100 GeV = 80.38 GeV. -/
def wBosonMassGeV : ℚ := 8038 / 100

theorem wb_mass_value : wBosonMassGeV = 8038 / 100 := rfl

theorem wb_mass_pos : 0 < wBosonMassGeV := by norm_num [wBosonMassGeV]

/-- The W mass sits far above the electron floor. -/
theorem wb_heavier_than_electron : electronMassMeV < wBosonMassGeV := by
  norm_num [electronMassMeV, wBosonMassGeV]

/-- The W mass sits below the Higgs mass. -/
theorem wb_below_higgs : wBosonMassGeV < higgsMassGeV := by
  norm_num [wBosonMassGeV, higgsMassGeV]

/-- SEQAX (both faces): the two-step loop composition. -/
theorem wb_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  hg_seqax

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem wb_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2 (both faces): the generation-3 coordinate differs
from both earlier coordinates. -/
theorem wb_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  bq_two_step

/-- PRIME_POINT (EP): the reference Vandermonde is nonzero
and the three reference coordinates are pairwise distinct. -/
theorem wb_prime_point :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      (referenceMassSq 0 ≠ referenceMassSq 1 ∧
        referenceMassSq 1 ≠ referenceMassSq 2 ∧
        referenceMassSq 2 ≠ referenceMassSq 0) :=
  hg_prime_point

/-- MOAT_CROSS (EP): the dispersive and lattice intervals
are separated by the witness. -/
theorem wb_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  hg_moat_cross

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem wb_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  hg_bridge_commutator

/-- BRIDGE_EXIST (EP): a nonzero bridge point exists at
reference coordinate one. -/
theorem wb_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  hg_bridge_exist

/-- The gauge census the W belongs to: four kinds. -/
theorem wb_gauge_census : Fintype.card GaugeKind = 4 := card_gaugeKind

/-- Capstone. -/
theorem w_boson_summary :
    wBosonMassGeV = 8038 / 100 ∧
      0 < wBosonMassGeV ∧
      electronMassMeV < wBosonMassGeV ∧
      wBosonMassGeV < higgsMassGeV ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      (referenceMassSq 2 ≠ referenceMassSq 1 ∧
        referenceMassSq 2 ≠ referenceMassSq 0) ∧
      (Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
        (referenceMassSq 0 ≠ referenceMassSq 1 ∧
          referenceMassSq 1 ≠ referenceMassSq 2 ∧
          referenceMassSq 2 ≠ referenceMassSq 0)) ∧
      ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
        (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y)) ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      Fintype.card GaugeKind = 4 :=
  ⟨wb_mass_value, wb_mass_pos, wb_heavier_than_electron,
    wb_below_higgs, wb_seqax, wb_tempd2, wb_two_step, wb_prime_point,
    wb_moat_cross, wb_bridge_commutator, wb_bridge_exist,
    wb_gauge_census⟩

end Uroboraeus.Physics.WBoson

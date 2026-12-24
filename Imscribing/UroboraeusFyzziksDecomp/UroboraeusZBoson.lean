import Imscribing.UroboraeusFyzziksDecomp.UroboraeusWBoson

/-!
# The Z boson (module 56)

Catalog entry `z_boson`
⟨𐑛𐑰𐑩𐑗𐑐𐑧𐑔𐑠𐑮𐑖𐑕𐑷⟩: the Z boson
(91.19 GeV), neutral-current mediator of weak
interactions, with diagonal flavor coupling. The
topology axis carries inclusion, since the Z couples
within flavor, a self-interaction, unlike the W
crossing between doublets. The criticality axis sits
at the complex-plane value, so no PHI_C arises, and the
two-step chirality axis gives TEMPD2. The composition
axis carries the sequential value, so SEQAX promotes on
both faces alongside TEMPD2. The exceptional face adds
PRIME_POINT, BRIDGE_COMM and BRIDGE_EXIST, and no
MOAT_CROSS: the crossing promotion is absent under the
inclusion topology. Read O1/O1; FP 1.3431, EP 1.1316.

Native realizations: SEQAX is the two-step loop
composition across the generation gap. TEMPD2 is the
nonzero two-step loop factor schwingerTerm^2 together
with the two-step reference distinctness. PRIME_POINT
is the primeness of the reference point: the Vandermonde
of the reference eigenvalues is nonzero, so the three
reference coordinates are pairwise distinct.
BRIDGE_COMM is the canonically non-vanishing probe
commutator. BRIDGE_EXIST is the existence of a nonzero
bridge point at reference coordinate one. The Z content
is the neutral-current mediator: mass 9119/100 GeV,
heavier than the W mass, lighter than the Higgs mass.
-/

namespace Uroboraeus.Physics.ZBoson

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.BottomQuark
open Uroboraeus.Physics.Higgs Uroboraeus.Physics.WBoson

/-- The Z boson mass: 9119/100 GeV = 91.19 GeV. -/
def zBosonMassGeV : ℚ := 9119 / 100

theorem zb_mass_value : zBosonMassGeV = 9119 / 100 := rfl

theorem zb_mass_pos : 0 < zBosonMassGeV := by norm_num [zBosonMassGeV]

/-- The Z mass sits far above the electron floor. -/
theorem zb_heavier_than_electron : electronMassMeV < zBosonMassGeV := by
  norm_num [electronMassMeV, zBosonMassGeV]

/-- The Z mass sits above the W mass. -/
theorem zb_heavier_than_w : wBosonMassGeV < zBosonMassGeV := by
  norm_num [wBosonMassGeV, zBosonMassGeV]

/-- The Z mass sits below the Higgs mass. -/
theorem zb_below_higgs : zBosonMassGeV < higgsMassGeV := by
  norm_num [zBosonMassGeV, higgsMassGeV]

/-- SEQAX (both faces): the two-step loop composition. -/
theorem zb_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  wb_seqax

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem zb_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2 (both faces): the generation-3 coordinate differs
from both earlier coordinates. -/
theorem zb_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  wb_two_step

/-- PRIME_POINT (EP): the reference Vandermonde is nonzero
and the three reference coordinates are pairwise distinct. -/
theorem zb_prime_point :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      (referenceMassSq 0 ≠ referenceMassSq 1 ∧
        referenceMassSq 1 ≠ referenceMassSq 2 ∧
        referenceMassSq 2 ≠ referenceMassSq 0) :=
  wb_prime_point

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem zb_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  wb_bridge_commutator

/-- BRIDGE_EXIST (EP): a nonzero bridge point exists at
reference coordinate one. -/
theorem zb_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  wb_bridge_exist

/-- The gauge census the Z belongs to: four kinds. -/
theorem zb_gauge_census : Fintype.card GaugeKind = 4 := card_gaugeKind

/-- Capstone. -/
theorem z_boson_summary :
    zBosonMassGeV = 9119 / 100 ∧
      0 < zBosonMassGeV ∧
      electronMassMeV < zBosonMassGeV ∧
      wBosonMassGeV < zBosonMassGeV ∧
      zBosonMassGeV < higgsMassGeV ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      (referenceMassSq 2 ≠ referenceMassSq 1 ∧
        referenceMassSq 2 ≠ referenceMassSq 0) ∧
      (Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
        (referenceMassSq 0 ≠ referenceMassSq 1 ∧
          referenceMassSq 1 ≠ referenceMassSq 2 ∧
          referenceMassSq 2 ≠ referenceMassSq 0)) ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      Fintype.card GaugeKind = 4 :=
  ⟨zb_mass_value, zb_mass_pos, zb_heavier_than_electron,
    zb_heavier_than_w, zb_below_higgs, zb_seqax, zb_tempd2,
    zb_two_step, zb_prime_point, zb_bridge_commutator,
    zb_bridge_exist, zb_gauge_census⟩

end Uroboraeus.Physics.ZBoson

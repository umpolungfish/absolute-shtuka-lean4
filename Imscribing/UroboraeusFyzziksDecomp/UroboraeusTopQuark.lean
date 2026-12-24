import Imscribing.UroboraeusFyzziksDecomp.UroboraeusBottomQuark

/-!
# The top quark (module 51)

Catalog entry `top_quark`
⟨𐑼𐑡𐑑𐑿𐑐𐑧𐑲𐑝⊙𐑖𐑳𐑴⟩: a third-generation
quark, charge 2/3, the heaviest particle in the Standard
Model, decays before hadronizing. The criticality axis
sits at the sealed value, so PHI_C promotes on both
faces; TEMPD2 promotes on both faces as with the other
quarks. The exceptional face adds BRIDGE_COMP,
BRIDGE_COMM, STITCH_3 and MOAT_BRIDGE_TYPE. Read
O2dag/O2dag; FP 1.5424, EP 1.0271. The chirality axis
carries the two-step value with the maximal scope and
heterogeneous stoichiometry beside it.

Native realizations: PHI_C is the mass round trip,
splitting the top mass to its square root and fusing
back returns the mass exactly, `mu o delta = id` for
the mass. TEMPD2 is the nonzero two-step loop factor
schwingerTerm^2 together with the two-step reference
distinctness: coordinate two differs from coordinate
one and from the floor. BRIDGE_COMP is the two-step
loop composition across the generation gap. BRIDGE_COMM
is the canonically non-vanishing probe commutator.
STITCH_3 is the three-generation census stitch.
MOAT_BRIDGE_TYPE is the moat/bridge split: a single
witness separates the dispersive and lattice HVP
intervals. The top content is the third-generation
up-type quark: reference coordinate two, mass 173000
MeV, heavier than the bottom mass 4180 MeV.
-/

namespace Uroboraeus.Physics.TopQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark
open Uroboraeus.Physics.UpQuark Uroboraeus.Physics.BottomQuark
open Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The top quark mass: 173000 MeV. -/
def topMassMeV : ℚ := 173000

theorem tq_mass_value : topMassMeV = 173000 := rfl

theorem tq_mass_pos : 0 < topMassMeV := by norm_num [topMassMeV]

/-- The top quark is heavier than its bottom partner. -/
theorem tq_heavier_than_bottom : bottomMassMeV < topMassMeV := by
  norm_num [bottomMassMeV, topMassMeV]

/-- Generation 3 sits at reference coordinate two. -/
theorem tq_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

/-- PHI_C (both faces): splitting the mass to `sqrt(m^2)`
and fusing back returns the mass (`mu o delta = id`). -/
theorem tq_phi_c :
    Real.sqrt ((topMassMeV : ℝ) ^ 2) = (topMassMeV : ℝ) := by
  apply Real.sqrt_sq
  norm_num [topMassMeV]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem tq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2 (both faces): the generation-3 coordinate differs
from both earlier coordinates. -/
theorem tq_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  bq_two_step

/-- BRIDGE_COMP (EP): the two-step loop composition. -/
theorem tq_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  bq_bridge_comp

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem tq_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  bq_bridge_commutator

/-- STITCH_3 (EP): the three-generation census stitch. -/
theorem tq_stitch :
    3 * generationLeptons = Fintype.card LeptonKind :=
  bq_stitch

/-- MOAT_BRIDGE_TYPE (EP): one witness separates the
dispersive and lattice intervals. -/
theorem tq_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w) ∧
      (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  bq_moat_bridge_type

/-- The quark census the top belongs to: six kinds. -/
theorem tq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem top_quark_summary :
    referenceMassSq 2 = 4 ∧
      topMassMeV = 173000 ∧
      0 < topMassMeV ∧
      bottomMassMeV < topMassMeV ∧
      Real.sqrt ((topMassMeV : ℝ) ^ 2) = (topMassMeV : ℝ) ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      (referenceMassSq 2 ≠ referenceMassSq 1 ∧
        referenceMassSq 2 ≠ referenceMassSq 0) ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      (∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w) ∧
        (∀ y : ℝ, y ∈ latticeInterval → w < y)) ∧
      Fintype.card QuarkKind = 6 :=
  ⟨tq_reference_two, tq_mass_value, tq_mass_pos,
    tq_heavier_than_bottom, tq_phi_c, tq_tempd2, tq_two_step,
    tq_bridge_comp, tq_bridge_commutator, tq_stitch,
    tq_moat_bridge_type, tq_census⟩

end Uroboraeus.Physics.TopQuark

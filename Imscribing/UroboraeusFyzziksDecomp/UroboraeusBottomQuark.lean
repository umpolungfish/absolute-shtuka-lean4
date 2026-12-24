import Imscribing.UroboraeusFyzziksDecomp.UroboraeusCharmQuark

/-!
# The bottom quark (module 50)

Catalog entry `bottom_quark`
⟨𐑼𐑡𐑑𐑿𐑐𐑧𐑲𐑝𐑢𐑖𐑳𐑴⟩: a third-generation quark,
charge -1/3, heavy. TEMPD2 promotes on both faces, as with
the first-generation quarks; the criticality axis sits at
the subcritical value, so no PHI_C arises. The exceptional
face adds BRIDGE_COMP, BRIDGE_COMM, STITCH_3 and
MOAT_BRIDGE_TYPE. Read O0/O0; FP 1.5824, EP 1.0863. The
chirality axis carries the two-step value with the maximal
scope and heterogeneous stoichiometry beside it.

Native realizations: TEMPD2 is the nonzero two-step loop
factor schwingerTerm^2 together with the two-step reference
distinctness: coordinate two differs from coordinate one
and from the floor. BRIDGE_COMP is the two-step loop
composition across the generation gap. BRIDGE_COMM is the
canonically non-vanishing probe commutator. STITCH_3 is
the three-generation census stitch. MOAT_BRIDGE_TYPE is
the moat/bridge split: a single witness separates the
dispersive and lattice HVP intervals. The bottom content is
the third-generation down-type quark: reference coordinate
two, mass 4180 MeV, heavier than the charm mass 1270 MeV.
-/

namespace Uroboraeus.Physics.BottomQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark
open Uroboraeus.Physics.UpQuark Uroboraeus.Physics.CharmQuark
open Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The bottom quark mass: 4180 MeV. -/
def bottomMassMeV : ℚ := 4180

theorem bq_mass_value : bottomMassMeV = 4180 := rfl

theorem bq_mass_pos : 0 < bottomMassMeV := by norm_num [bottomMassMeV]

/-- The bottom quark is heavier than its charm partner. -/
theorem bq_heavier_than_charm : charmMassMeV < bottomMassMeV := by
  norm_num [charmMassMeV, bottomMassMeV]

/-- Generation 3 sits at reference coordinate two. -/
theorem bq_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem bq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2 (both faces): the generation-3 coordinate differs
from both earlier coordinates. -/
theorem bq_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 := by
  constructor <;> simp [referenceMassSq]

/-- BRIDGE_COMP (EP): the two-step loop composition. -/
theorem bq_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem bq_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  Uroboraeus.Physics.MuonDecay.commutator_ne_zero

/-- STITCH_3 (EP): the three-generation census stitch. -/
theorem bq_stitch :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (EP): one witness separates the
dispersive and lattice intervals. -/
theorem bq_moat_bridge_type :
    ∃ w : ℝ, (∀ x : ℝ, x ∈ dispersiveInterval → x < w) ∧
      (∀ y : ℝ, y ∈ latticeInterval → w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- The quark census the bottom belongs to: six kinds. -/
theorem bq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem bottom_quark_summary :
    referenceMassSq 2 = 4 ∧
      bottomMassMeV = 4180 ∧
      0 < bottomMassMeV ∧
      charmMassMeV < bottomMassMeV ∧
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
  ⟨bq_reference_two, bq_mass_value, bq_mass_pos,
    bq_heavier_than_charm, bq_tempd2, bq_two_step, bq_bridge_comp,
    bq_bridge_commutator, bq_stitch, bq_moat_bridge_type, bq_census⟩

end Uroboraeus.Physics.BottomQuark

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusQuark

/-!
# The up quark (module 46)

Catalog entry `up_quark` ⟨𐑼𐑡𐑑𐑿𐑐𐑘𐑲𐑝𐑢𐑖𐑙𐑴⟩: the lightest
quark, charge 2/3, constituent of protons and neutrons. Unlike
the lepton readout, the up quark carries the two-step
chirality axis on both faces: FP promotes TEMPD2, and EP
promotes BRIDGE_COMP, BRIDGE_COMM, STITCH_3, TEMPD2. Read
O0/O0; FP 1.857, EP 1.5359. The scope axis sits at the maximal
value and the winding axis at the binary value.

Native realizations: TEMPD2 is the nonzero two-step loop
factor schwingerTerm^2. BRIDGE_COMP is the composition of two
loop steps: the scale at depth two factors through depth zero.
BRIDGE_COMM is the nonvanishing probe commutator. STITCH_3 is
the three-generation census. The up content is the floor:
coordinate zero, mass 216/100 MeV, positive and heavier than
the electron floor mass 511/1000 MeV, the lightest quark of
the census.
-/

namespace Uroboraeus.Physics.UpQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark

/-- The up quark mass: 216/100 MeV. -/
def upMassMeV : ℚ := 216 / 100

theorem upq_mass_value : upMassMeV = 216 / 100 := rfl

theorem upq_mass_pos : 0 < upMassMeV := by norm_num [upMassMeV]

/-- The up quark is heavier than the electron floor. -/
theorem upq_heavier_than_electron :
    electronMassMeV < upMassMeV := by norm_num [electronMassMeV, upMassMeV]

/-- The up quark sits at the floor, reference coordinate zero. -/
theorem upq_reference_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem upq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- BRIDGE_COMP (EP): two loop steps compose, the depth-two
scale factors through depth zero. -/
theorem upq_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_COMM (EP): the probe commutator does not vanish. -/
theorem upq_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3 (EP): three generations, two leptons each. -/
theorem upq_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The quark census the up belongs to: six kinds. -/
theorem upq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem up_quark_summary :
    referenceMassSq 0 = 0 ∧
      upMassMeV = 216 / 100 ∧
      0 < upMassMeV ∧
      electronMassMeV < upMassMeV ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      Fintype.card QuarkKind = 6 :=
  ⟨upq_reference_zero, upq_mass_value, upq_mass_pos,
    upq_heavier_than_electron, upq_tempd2, upq_bridge_comp,
    upq_bridge_commutator, upq_stitch, upq_census⟩

end Uroboraeus.Physics.UpQuark

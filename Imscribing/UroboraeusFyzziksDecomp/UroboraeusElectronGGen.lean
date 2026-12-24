import Imscribing.UroboraeusFyzziksDecomp.UroboraeusTauHGen

/-!
# Electron with the G generation marker (module 42)

Catalog entry `electron_G_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
electron re-encoded with the G_beta marker as the gen-1 tag on
the canonical lepton tuple. The catalog test asks whether G
encodes generation. The tuple is the lepton tuple itself, and
the readout agrees with the lepton readout in every axis,
atom, and distance: FP 1.9526, EP 1.7, O0/O0. The G marker
changes nothing, mirroring the H test of module 39: generation
is carried by the reference coordinate, not by the marker axis.
The EP face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point with the tagged electron at coordinate zero.
BRIDGE_COMM is the nonvanishing probe commutator. STITCH_3 is
the three-generation census. The generation-1 content is the
electron mass 511/1000 MeV and the electron-flavor survival
probability 141/208 at the Horn point.
-/

namespace Uroboraeus.Physics.ElectronGGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.PMNSMatrix

/-- G tags generation 1, which lives at reference coordinate
zero in this development. -/
theorem ggen_reference_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem ggen_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem ggen_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem ggen_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The generation-1 charged lepton tagged by G is the electron:
mass 511/1000 MeV, positive. -/
theorem ggen_electron_mass :
    electronMassMeV = 511 / 1000 ∧ 0 < electronMassMeV :=
  ⟨electron_mass_value, electron_mass_pos⟩

/-- The electron-flavor survival probability at the Horn point,
the generation-1 oscillation content: 141/208. -/
theorem ggen_survival : entryProb 0 0 = 141 / 208 := entryProb_00

/-- The charged-to-neutral census the marker does not alter:
three charged leptons among six. -/
theorem ggen_charged_census :
    Fintype.card Electron.ChargedKind + 3 = Fintype.card LeptonKind :=
  charged_within_leptons

/-- Capstone. -/
theorem electron_g_gen_summary :
    referenceMassSq 0 = 0 ∧
      electronMassMeV = 511 / 1000 ∧
      0 < electronMassMeV ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 0 0 = 141 / 208 ∧
      Fintype.card Electron.ChargedKind + 3 = Fintype.card LeptonKind :=
  ⟨electron_reference_zero, electron_mass_value, electron_mass_pos,
    ggen_prime_point.1, ggen_prime_point.2.1, ggen_prime_point.2.2.1,
    ggen_prime_point.2.2.2, ggen_bridge_commutator, ggen_stitch,
    ggen_survival, ggen_charged_census⟩

end Uroboraeus.Physics.ElectronGGen

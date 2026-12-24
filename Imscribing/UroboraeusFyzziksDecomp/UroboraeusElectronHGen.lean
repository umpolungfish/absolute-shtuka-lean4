import Imscribing.UroboraeusFyzziksDecomp.UroboraeusTauNeutrino

/-!
# Electron with the H generation marker (module 39)

Catalog entry `electron_H_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
electron re-encoded with the H_closeomega marker as the gen-1
tag on the canonical lepton tuple. The catalog test asks
whether H encodes generation. The tuple is the lepton tuple
itself, and every promoted atom and distance agrees with the
lepton readout, so the H marker changes nothing in the
measurement: generation is carried by the reference coordinate,
not by the marker axis. Read O0/O0; FP distance 1.9526, EP 1.7.
The EP face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point with the tagged electron at coordinate zero.
BRIDGE_COMM is the nonvanishing probe commutator. STITCH_3 is
the three-generation census. The generation-1 content is the
electron mass 511/1000 MeV and the electron-flavor survival
probability 141/208 at the Horn point.
-/

namespace Uroboraeus.Physics.ElectronHGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.PMNSMatrix

/-- H tags generation 1, which lives at reference coordinate
zero in this development. -/
theorem hgen_reference_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem hgen_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem hgen_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem hgen_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The generation-1 charged lepton tagged by H is the electron:
mass 511/1000 MeV, positive. -/
theorem hgen_electron_mass :
    electronMassMeV = 511 / 1000 ∧ 0 < electronMassMeV :=
  ⟨electron_mass_value, electron_mass_pos⟩

/-- The electron-flavor survival probability at the Horn point,
the generation-1 oscillation content: 141/208. -/
theorem hgen_survival : entryProb 0 0 = 141 / 208 := entryProb_00

/-- The charged-to-neutral census the marker does not alter:
three charged leptons among six. -/
theorem hgen_charged_census :
    Fintype.card Electron.ChargedKind + 3 = Fintype.card LeptonKind :=
  charged_within_leptons

/-- Capstone. -/
theorem electron_h_gen_summary :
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
    hgen_prime_point.1, hgen_prime_point.2.1, hgen_prime_point.2.2.1,
    hgen_prime_point.2.2.2, hgen_bridge_commutator, hgen_stitch,
    hgen_survival, hgen_charged_census⟩

end Uroboraeus.Physics.ElectronHGen

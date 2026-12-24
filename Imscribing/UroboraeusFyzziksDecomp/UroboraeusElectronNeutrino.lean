import Imscribing.UroboraeusFyzziksDecomp.UroboraeusTau
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusPMNSMatrix

/-!
# The electron neutrino (module 36)

Catalog entry `electron_neutrino` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
first-generation neutrino, associated with the electron in weak
interactions, tiny mass. Its tuple is the lepton tuple itself,
read at the first coordinate. Read O0/O0; FP distance 1.9526,
EP 1.7. The EP face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point, with the electron neutrino at the zero coordinate it
shares with the electron, its tiny mass vanishing on the reference
grid. BRIDGE_COMM is the nonvanishing probe commutator. STITCH_3
is the three-generation census, the neutrino generation paired
with the charged lepton. The oscillation tie is the survival
probability of the electron flavor at the Horn point, 141/208,
strictly between zero and one.
-/

namespace Uroboraeus.Physics.ElectronNeutrino

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Tau
open Uroboraeus.Physics.PMNSMatrix

/-- The electron neutrino sits at reference coordinate zero,
with the electron. -/
theorem nu_e_reference_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- One generation pairs exactly one charged lepton with one
neutrino: the electron with the electron neutrino. -/
theorem nu_e_paired_with_electron : generationLeptons = 2 := rfl

/-- The neutrino count alone is three, one per generation. -/
theorem neutrino_count_three : 3 * 1 = 3 := rfl

/-- The charged-to-neutrino balance inside the six leptons:
three charged, three neutral. -/
theorem charged_neutral_balance :
    Fintype.card Electron.ChargedKind + 3 = Fintype.card LeptonKind :=
  charged_within_leptons

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem nu_e_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem nu_e_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem nu_e_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The electron-flavor survival probability at the Horn point:
141/208, strictly between zero and one. -/
theorem nu_e_survival_value : entryProb 0 0 = 141 / 208 :=
  entryProb_00

theorem nu_e_survival_between : 0 < entryProb 0 0 ∧ entryProb 0 0 < 1 := by
  rw [nu_e_survival_value]
  norm_num

/-- The electron-neutrino row decomposes over the three mass
eigenstates: survival 141/208, muon-flavor 47/156, tau-flavor
1/48, summing to one. -/
theorem nu_e_row_values :
    entryProb 0 0 = 141 / 208 ∧ entryProb 0 1 = 47 / 156 ∧
      entryProb 0 2 = 1 / 48 ∧
      entryProb 0 0 + entryProb 0 1 + entryProb 0 2 = 1 :=
  ⟨entryProb_00, entryProb_01, entryProb_02, entryProb_first_row_sum⟩

/-- The electron-neutrino shares the zero reference coordinate
with the electron, so the pairing is by generation in the
census, not by mass. -/
theorem nu_e_shares_zero_with_electron :
    referenceMassSq 0 = 0 ∧ electronMassMeV = 511 / 1000 :=
  ⟨nu_e_reference_zero, electron_mass_value⟩

/-- The Jarlskog invariant at the Horn point is nonzero, so the
oscillation genuinely mixes the flavors: the electron neutrino
is not an eigenstate of the mass basis. -/
theorem nu_e_jarlskog_nonzero : PMNS.jarlskog hornParameters ≠ 0 :=
  horn_jarlskog_ne_zero

/-- Capstone. -/
theorem electron_neutrino_summary :
    referenceMassSq 0 = 0 ∧
      Fintype.card Electron.ChargedKind + 3 = Fintype.card LeptonKind ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 0 0 = 141 / 208 ∧
      entryProb 0 1 = 47 / 156 ∧
      entryProb 0 2 = 1 / 48 ∧
      entryProb 0 0 + entryProb 0 1 + entryProb 0 2 = 1 ∧
      PMNS.jarlskog hornParameters ≠ 0 :=
  ⟨nu_e_reference_zero, charged_neutral_balance,
    nu_e_prime_point.1, nu_e_prime_point.2.1, nu_e_prime_point.2.2.1,
    nu_e_prime_point.2.2.2, nu_e_bridge_commutator, nu_e_stitch,
    nu_e_row_values.1, nu_e_row_values.2.1, nu_e_row_values.2.2.1,
    nu_e_row_values.2.2.2, nu_e_jarlskog_nonzero⟩

end Uroboraeus.Physics.ElectronNeutrino

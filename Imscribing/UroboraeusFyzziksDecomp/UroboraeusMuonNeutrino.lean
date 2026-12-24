import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectronNeutrino

/-!
# The muon neutrino (module 37)

Catalog entry `muon_neutrino` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
second-generation neutrino, associated with the muon in weak
interactions, tiny mass. Its tuple is the lepton tuple itself,
read at the second coordinate. Read O0/O0; FP distance 1.9526,
EP 1.7. The EP face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point, with the muon neutrino at coordinate one, the
coordinate it shares with the muon. BRIDGE_COMM is the
nonvanishing probe commutator. STITCH_3 is the three-generation
census, the neutrino generation paired with the charged lepton.
The oscillation tie: the muon-to-tau appearance probability at
the Horn point is 376/663, the largest entry of the second row,
strictly between zero and one; the column totals to one evolving
over the three families.
-/

namespace Uroboraeus.Physics.MuonNeutrino

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon
open Uroboraeus.Physics.PMNSMatrix

/-- The muon neutrino sits at reference coordinate one, with
the muon. -/
theorem nu_mu_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- The muon neutrino shares its generation coordinate with the
muon. -/
theorem nu_mu_shares_with_muon :
    referenceMassSq 1 = 1 ∧ muonMassMeV = 5283 / 50 :=
  ⟨nu_mu_reference_one, muon_mass_value⟩

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem nu_mu_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem nu_mu_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem nu_mu_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The muon-to-tau appearance probability at the Horn point:
376/663, strictly between zero and one. -/
theorem nu_mu_appearance_value : entryProb 1 2 = 376 / 663 :=
  entryProb_12

theorem nu_mu_appearance_between : 0 < entryProb 1 2 ∧ entryProb 1 2 < 1 := by
  rw [nu_mu_appearance_value]
  norm_num

/-- The muon neutrino evolves over the three mass families at
unit phase: the survival probability at the Horn point is one,
by unitarity of the mixing matrix. -/
theorem nu_mu_survival :
    NeutrinoOscillation.oscillationProbability
      PMNSMatrix.hornParameters (fun _ => (1 : ℂ)) 1 1 = 1 :=
  NeutrinoOscillation.oscillationProbability_unit_phase_self
    PMNSMatrix.hornParameters 1

/-- The muon-neutrino column evolves with total probability one
under a unit phase. -/
theorem nu_mu_column_total (phase : Family → ℂ)
    (hphase : UnitPhase phase) :
    NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 0 1 +
      NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 1 1 +
      NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 2 1 = 1 :=
  NeutrinoOscillation.totalProbability_eq_one_of_unit
    PMNSMatrix.hornParameters phase hphase 1

/-- The Jarlskog invariant at the Horn point is nonzero, so the
muon neutrino genuinely mixes with the other flavors. -/
theorem nu_mu_jarlskog_nonzero :
    PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  PMNSMatrix.horn_jarlskog_ne_zero

/-- Capstone. -/
theorem muon_neutrino_summary :
    referenceMassSq 1 = 1 ∧
      muonMassMeV = 5283 / 50 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 1 2 = 376 / 663 ∧
      NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters (fun _ => (1 : ℂ)) 1 1 = 1 ∧
      PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  ⟨nu_mu_reference_one, muon_mass_value, nu_mu_prime_point.1,
    nu_mu_prime_point.2.1, nu_mu_prime_point.2.2.1,
    nu_mu_prime_point.2.2.2, nu_mu_bridge_commutator, nu_mu_stitch,
    nu_mu_appearance_value, nu_mu_survival, nu_mu_jarlskog_nonzero⟩

end Uroboraeus.Physics.MuonNeutrino

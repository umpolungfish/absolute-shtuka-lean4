import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonNeutrino

/-!
# The tau neutrino (module 38)

Catalog entry `tau_neutrino` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
third-generation neutrino, associated with the tau in weak
interactions, tiny mass. Its tuple is the lepton tuple itself,
read at the third coordinate. Read O0/O0; FP distance 1.9526,
EP 1.7. The EP face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point, with the tau neutrino at coordinate two, the
coordinate it shares with the tau. BRIDGE_COMM is the
nonvanishing probe commutator. STITCH_3 is the three-generation
census the tau neutrino closes. The oscillation tie: the tau
survival probability at the Horn point is 1457/3536, strictly
between zero and one; the column evolves with total probability
one under a unit phase.
-/

namespace Uroboraeus.Physics.TauNeutrino

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Tau
open Uroboraeus.Physics.PMNSMatrix

/-- The tau neutrino sits at reference coordinate two, with the
tau. -/
theorem nu_tau_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

theorem nu_tau_shares_with_tau :
    referenceMassSq 2 = 4 ∧ tauMassMeV = 1777 :=
  ⟨nu_tau_reference_two, tau_mass_value⟩

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem nu_tau_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem nu_tau_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem nu_tau_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The tau survival probability at the Horn point: 1457/3536,
strictly between zero and one. -/
theorem nu_tau_survival_value : entryProb 2 2 = 1457 / 3536 :=
  entryProb_22

theorem nu_tau_survival_between : 0 < entryProb 2 2 ∧ entryProb 2 2 < 1 := by
  rw [nu_tau_survival_value]
  norm_num

/-- The tau neutrino column evolves with total probability one
under a unit phase. -/
theorem nu_tau_column_total (phase : Family → ℂ)
    (hphase : UnitPhase phase) :
    NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 0 2 +
      NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 1 2 +
      NeutrinoOscillation.oscillationProbability
        PMNSMatrix.hornParameters phase 2 2 = 1 :=
  NeutrinoOscillation.totalProbability_eq_one_of_unit
    PMNSMatrix.hornParameters phase hphase 2

/-- The Jarlskog invariant at the Horn point is nonzero. -/
theorem nu_tau_jarlskog_nonzero :
    PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  PMNSMatrix.horn_jarlskog_ne_zero

/-- Capstone. -/
theorem tau_neutrino_summary :
    referenceMassSq 2 = 4 ∧
      tauMassMeV = 1777 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 2 2 = 1457 / 3536 ∧
      PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  ⟨nu_tau_reference_two, tau_mass_value, nu_tau_prime_point.1,
    nu_tau_prime_point.2.1, nu_tau_prime_point.2.2.1,
    nu_tau_prime_point.2.2.2, nu_tau_bridge_commutator, nu_tau_stitch,
    nu_tau_survival_value, nu_tau_jarlskog_nonzero⟩

end Uroboraeus.Physics.TauNeutrino

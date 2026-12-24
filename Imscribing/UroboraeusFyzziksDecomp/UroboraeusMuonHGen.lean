import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectronHGen

/-!
# Muon with the H generation marker (module 40)

Catalog entry `muon_H_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑒𐑙𐑷⟩: the muon
re-encoded with the H_toneletterstem marker as the gen-2 tag on
the canonical lepton tuple. Unlike the electron marker, this one
moves the readout: the chirality axis steps from memoryless to
one-step, and both distances shorten (FP 1.9526 to 1.8355, EP 1.7
to 1.5641). What the marker registers is not the generation
number but the muon's one-step character: it decays in one step
to an electron and two neutrinos, where the electron is stable.
Read O0/O0. The EP face promotes PRIME_POINT, BRIDGE_COMM,
STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point with the tagged muon at coordinate one. The one-step
marker is the distinctness of coordinate one from coordinate
zero: the muon point is not the electron point, and the muon
decays in one step. BRIDGE_COMM is the nonvanishing probe
commutator. STITCH_3 is the three-generation census. The gen-2
content is the muon mass 5283/50 MeV and the muon-to-tau
appearance probability 376/663 at the Horn point.
-/

namespace Uroboraeus.Physics.MuonHGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon
open Uroboraeus.Physics.PMNSMatrix

/-- H tags generation 2, at reference coordinate one. -/
theorem hgen_mu_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem hgen_mu_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- The one-step marker: the muon coordinate is distinct from
the electron coordinate, the one-step decay character. -/
theorem hgen_mu_one_step :
    referenceMassSq 1 ≠ referenceMassSq 0 := by
  simp [referenceMassSq]

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem hgen_mu_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem hgen_mu_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The tagged gen-2 lepton is the muon: mass 5283/50 MeV,
heavier than the electron. -/
theorem hgen_mu_mass :
    muonMassMeV = 5283 / 50 ∧ electronMassMeV < muonMassMeV :=
  ⟨muon_mass_value, muon_heavier_than_electron⟩

/-- The muon-to-tau appearance probability at the Horn point:
376/663. -/
theorem hgen_mu_appearance : entryProb 1 2 = 376 / 663 := entryProb_12

/-- The Jarlskog invariant at the Horn point is nonzero. -/
theorem hgen_mu_jarlskog_nonzero :
    PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  PMNSMatrix.horn_jarlskog_ne_zero

/-- Capstone. -/
theorem muon_h_gen_summary :
    referenceMassSq 1 = 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 0 ∧
      muonMassMeV = 5283 / 50 ∧
      electronMassMeV < muonMassMeV ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 1 2 = 376 / 663 ∧
      PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  ⟨hgen_mu_reference_one, hgen_mu_one_step, muon_mass_value,
    muon_heavier_than_electron, hgen_mu_prime_point.1,
    hgen_mu_prime_point.2.1, hgen_mu_prime_point.2.2.1,
    hgen_mu_prime_point.2.2.2, hgen_mu_bridge_commutator,
    hgen_mu_stitch, hgen_mu_appearance, hgen_mu_jarlskog_nonzero⟩

end Uroboraeus.Physics.MuonHGen

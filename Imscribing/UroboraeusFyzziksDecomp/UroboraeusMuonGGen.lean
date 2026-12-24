import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectronGGen

/-!
# Muon with the G generation marker (module 43)

Catalog entry `muon_G_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑔𐑝𐑢𐑓𐑙𐑷⟩: the muon
re-encoded with the G_gamma marker as the gen-2 tag on the
canonical lepton tuple. Unlike the electron G marker, which
changed nothing, this one moves the readout, but on a
different axis from the H marker of module 40: the scope axis
steps from local to mesoscale, while the chirality axis stays
memoryless. Both distances shorten, less than the H muon did:
FP 1.9526 to 1.91, EP 1.7 to 1.6509. What the marker registers
is the muon's mesoscale reach: a nonzero element present at
the intermediate reference scale. Read O0/O0. The EP face
promotes PRIME_POINT, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate
reference mass point with the tagged muon at coordinate one.
BRIDGE_EXIST is the nonzero reference-scale element at
coordinate one, in the spectrum against the zero point.
The mesoscale step is coordinate one strictly between the
zero point and coordinate two. BRIDGE_COMM is the
nonvanishing probe commutator. STITCH_3 is the
three-generation census. The gen-2 content is the muon mass
5283/50 MeV and the muon-to-tau appearance probability
376/663 at the Horn point.
-/

namespace Uroboraeus.Physics.MuonGGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon
open Uroboraeus.Physics.PMNSMatrix

/-- G tags generation 2, at reference coordinate one. -/
theorem ggen_mu_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem ggen_mu_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_EXIST: a nonzero element at the mesoscale reference
point, coordinate one against the zero point. -/
theorem ggen_mu_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- The mesoscale marker: coordinate one sits strictly
between the zero point and coordinate two. -/
theorem ggen_mu_mesoscale :
    0 < referenceMassSq 1 ∧ referenceMassSq 1 < referenceMassSq 2 := by
  have h1 : referenceMassSq 1 = 1 := by simp [referenceMassSq]
  have h2 : referenceMassSq 2 = 4 := by simp [referenceMassSq]
  rw [h1, h2]
  norm_num

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem ggen_mu_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem ggen_mu_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The tagged gen-2 lepton is the muon: mass 5283/50 MeV,
heavier than the electron. -/
theorem ggen_mu_mass :
    muonMassMeV = 5283 / 50 ∧ electronMassMeV < muonMassMeV :=
  ⟨muon_mass_value, muon_heavier_than_electron⟩

/-- The muon-to-tau appearance probability at the Horn point:
376/663. -/
theorem ggen_mu_appearance : entryProb 1 2 = 376 / 663 := entryProb_12

/-- The Jarlskog invariant at the Horn point is nonzero. -/
theorem ggen_mu_jarlskog_nonzero :
    PMNS.jarlskog PMNSMatrix.hornParameters ≠ 0 :=
  PMNSMatrix.horn_jarlskog_ne_zero

/-- Capstone. -/
theorem muon_g_gen_summary :
    referenceMassSq 1 = 1 ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      (0 < referenceMassSq 1 ∧ referenceMassSq 1 < referenceMassSq 2) ∧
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
  ⟨ggen_mu_reference_one, ggen_mu_bridge_exist, ggen_mu_mesoscale,
    muon_mass_value, muon_heavier_than_electron, ggen_mu_prime_point.1,
    ggen_mu_prime_point.2.1, ggen_mu_prime_point.2.2.1,
    ggen_mu_prime_point.2.2.2, ggen_mu_bridge_commutator,
    ggen_mu_stitch, ggen_mu_appearance, ggen_mu_jarlskog_nonzero⟩

end Uroboraeus.Physics.MuonGGen

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonGGen

/-!
# Tau with the G generation marker (module 44)

Catalog entry `tau_G_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑲𐑝𐑢𐑓𐑙𐑷⟩: the tau
re-encoded with the G_revapostrophe marker as the gen-3 tag on
the canonical lepton tuple (the marker meets the Higgs at
G_revapostrophe). The G ladder steps the scope axis instead
of the chirality axis used by the H ladder: local (electron,
unchanged), mesoscale (muon), maximal (tau). The chirality
axis stays memoryless throughout, and the distances come out
at the lepton values FP 1.9526, EP 1.7 even though the scope
value has moved to the top of its range. Read O0/O0. The EP
face promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate
reference mass point with the tagged tau at coordinate two.
The maximal marker is coordinate two strictly above both
lower coordinates: the top of the reference spectrum, every
lower point properly contained beneath it. BRIDGE_COMM is
the nonvanishing probe commutator. STITCH_3 is the
three-generation census the tau closes. The gen-3 content is
the tau mass 1777 MeV and the tau survival probability
1457/3536 at the Horn point.
-/

namespace Uroboraeus.Physics.TauGGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon
open Uroboraeus.Physics.Tau Uroboraeus.Physics.PMNSMatrix

/-- G tags generation 3, at reference coordinate two. -/
theorem ggen_tau_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem ggen_tau_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- The maximal marker: coordinate two sits strictly above
both lower coordinates, the top of the reference spectrum. -/
theorem ggen_tau_maximal :
    referenceMassSq 0 < referenceMassSq 2 ∧
      referenceMassSq 1 < referenceMassSq 2 := by
  have h0 : referenceMassSq 0 = 0 := by simp [referenceMassSq]
  have h1 : referenceMassSq 1 = 1 := by simp [referenceMassSq]
  have h2 : referenceMassSq 2 = 4 := by simp [referenceMassSq]
  rw [h0, h1, h2]
  constructor <;> norm_num

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem ggen_tau_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem ggen_tau_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The tagged gen-3 lepton is the tau: mass 1777 MeV,
heavier than the muon. -/
theorem ggen_tau_mass :
    tauMassMeV = 1777 ∧ muonMassMeV < tauMassMeV :=
  ⟨tau_mass_value, tau_heavier_than_muon⟩

/-- The tau survival probability at the Horn point: 1457/3536. -/
theorem ggen_tau_survival : entryProb 2 2 = 1457 / 3536 := entryProb_22

/-- SEQAX: the two-step loop scale at the tagged point. -/
theorem ggen_tau_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- Capstone. -/
theorem tau_g_gen_summary :
    referenceMassSq 2 = 4 ∧
      (referenceMassSq 0 < referenceMassSq 2 ∧
        referenceMassSq 1 < referenceMassSq 2) ∧
      tauMassMeV = 1777 ∧
      muonMassMeV < tauMassMeV ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 2 2 = 1457 / 3536 ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  ⟨ggen_tau_reference_two, ggen_tau_maximal, tau_mass_value,
    tau_heavier_than_muon, ggen_tau_prime_point.1,
    ggen_tau_prime_point.2.1, ggen_tau_prime_point.2.2.1,
    ggen_tau_prime_point.2.2.2, ggen_tau_bridge_commutator,
    ggen_tau_stitch, ggen_tau_survival, ggen_tau_seqax⟩

end Uroboraeus.Physics.TauGGen

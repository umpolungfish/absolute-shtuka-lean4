import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuon

/-!
# The tau lepton (module 35)

Catalog entry `tau_lepton` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: the
third-generation charged lepton, mass 1.777 GeV, heavy, decaying
rapidly. Its tuple is the lepton tuple itself, read at the third
coordinate. Read O0/O0; FP distance 1.9526, EP 1.7. The EP face
promotes PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point with the tau at coordinate two. BRIDGE_COMM is the
nonvanishing probe commutator. STITCH_3 is the three-generation
census: three generations stitched as two leptons each, the tau
closing the third stitch.
-/

namespace Uroboraeus.Physics.Tau

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon

/-- The tau mass in MeV: 1777. -/
def tauMassMeV : ℚ := 1777

theorem tau_mass_value : tauMassMeV = 1777 := rfl

theorem tau_mass_pos : 0 < tauMassMeV := by
  norm_num [tauMassMeV]

/-- The tau is heavier than the muon. -/
theorem tau_heavier_than_muon : muonMassMeV < tauMassMeV := by
  norm_num [muonMassMeV, tauMassMeV]

/-- The tau to muon mass ratio: between 16 and 17 muon masses. -/
theorem tau_ratio_bounds :
    16 * muonMassMeV < tauMassMeV ∧ tauMassMeV < 17 * muonMassMeV :=
  ⟨by norm_num [muonMassMeV, tauMassMeV],
   by norm_num [muonMassMeV, tauMassMeV]⟩

/-- The tau sits at reference coordinate two. -/
theorem tau_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem tau_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem tau_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem tau_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The full ordering of the three reference points, closed by
the tau. -/
theorem tau_closes_ordering :
    referenceMassSq 0 < referenceMassSq 1 ∧
      referenceMassSq 1 < referenceMassSq 2 :=
  muon_between_reference

/-- Capstone. -/
theorem tau_summary :
    tauMassMeV = 1777 ∧
      0 < tauMassMeV ∧
      muonMassMeV < tauMassMeV ∧
      16 * muonMassMeV < tauMassMeV ∧
      tauMassMeV < 17 * muonMassMeV ∧
      referenceMassSq 2 = 4 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      referenceMassSq 0 < referenceMassSq 1 ∧
      referenceMassSq 1 < referenceMassSq 2 := by
  refine ⟨tau_mass_value, tau_mass_pos, tau_heavier_than_muon,
    tau_ratio_bounds.1, tau_ratio_bounds.2, tau_reference_two,
    tau_prime_point.1, tau_prime_point.2.1, tau_prime_point.2.2.1,
    tau_prime_point.2.2.2, tau_bridge_commutator, tau_stitch,
    tau_closes_ordering.1, tau_closes_ordering.2⟩

end Uroboraeus.Physics.Tau

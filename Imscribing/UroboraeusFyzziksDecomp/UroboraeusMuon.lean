import Imscribing.UroboraeusFyzziksDecomp.UroboraeusElectron

/-!
# The muon (module 34)

Catalog entry `muon` ⟨𐑛𐑰𐑩𐑗𐑐𐑪𐑔𐑠𐑢𐑒𐑕𐑷⟩: the second-generation
charged lepton, spin one half, mass 105.66 MeV, about 207 times
the electron mass, unstable with a 2.2 microsecond lifetime,
decaying through the weak interaction to an electron and two
neutrinos. Notable for its anomalous magnetic moment. Read
O0/O0; FP distance 1.4967, EP 1.2647. FP promotes SEQAX; EP
promotes PRIME_POINT, BRIDGE_COMM, INFINITE_EXT, BRIDGE_EXIST,
SEQAX.

Native realizations: PRIME_POINT is again the nondegenerate
reference mass point, with the muon at coordinate one.
BRIDGE_COMM is the nonvanishing probe commutator. INFINITE_EXT
is the unbounded perturbative loop tower: at every finite cut
the extension continues with a nonzero term, the tau equals
infinity clause of the EP face. BRIDGE_EXIST is the nonzero
mass coordinate and the seesaw witness, shared with the electron
sector. SEQAX is the two-step loop-scale multiplication.
-/

namespace Uroboraeus.Physics.Muon

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron

/-- The muon mass in MeV: 105.66 = 5283/50. -/
def muonMassMeV : ℚ := 5283 / 50

theorem muon_mass_value : muonMassMeV = 5283 / 50 := rfl

theorem muon_mass_pos : 0 < muonMassMeV := by
  norm_num [muonMassMeV]

/-- The muon is heavier than the electron. -/
theorem muon_heavier_than_electron : electronMassMeV < muonMassMeV := by
  norm_num [electronMassMeV, muonMassMeV]

/-- The mass ratio is about 207: between 206 and 208 electron
masses. -/
theorem muon_ratio_bounds :
    206 * electronMassMeV < muonMassMeV ∧
      muonMassMeV < 208 * electronMassMeV :=
  ⟨by norm_num [electronMassMeV, muonMassMeV],
   by norm_num [electronMassMeV, muonMassMeV]⟩

/-- The muon sits at reference coordinate one. -/
theorem muon_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem muon_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_EXIST: a nonzero mass coordinate exists in the sector. -/
theorem muon_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- BRIDGE_EXIST at the seesaw scale. -/
theorem muon_seesaw_bridge :
    ∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1 :=
  electron_seesaw_bridge

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem muon_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- INFINITE_EXT: at every cut the loop tower continues with a
nonzero next term; the extension never terminates at finite
order. -/
theorem muon_infinite_ext (n : ℕ) : loopScale n ≠ 0 :=
  ne_of_gt (loopScale_pos n)

/-- INFINITE_EXT in successor form: the tower extends past any
prescribed cut by a nonzero factor. -/
theorem muon_infinite_ext_succ (n : ℕ) :
    loopScale (n + 1) ≠ 0 ∧ loopScale (n + 1) = loopScale n * schwingerTerm :=
  ⟨muon_infinite_ext (n + 1), by simp [loopScale, pow_succ]⟩

/-- SEQAX: the two-step loop-scale multiplication. -/
theorem muon_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- TEMPD2: the two-step loop factor is nonzero. -/
theorem muon_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- STITCH_3: three generations, two leptons each. -/
theorem muon_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The muon sits strictly between the distinct reference points
0 and 4, inside the nondegenerate sector. -/
theorem muon_between_reference :
    referenceMassSq 0 < referenceMassSq 1 ∧
      referenceMassSq 1 < referenceMassSq 2 := by
  have h0 : referenceMassSq 0 = (0 : ℝ) := by simp [referenceMassSq]
  have h2 : referenceMassSq 2 = (4 : ℝ) := by simp [referenceMassSq]
  rw [h0, muon_reference_one, h2]
  norm_num

/-- Capstone. -/
theorem muon_summary :
    muonMassMeV = 5283 / 50 ∧
      0 < muonMassMeV ∧
      electronMassMeV < muonMassMeV ∧
      206 * electronMassMeV < muonMassMeV ∧
      muonMassMeV < 208 * electronMassMeV ∧
      referenceMassSq 1 = 1 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      (∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1) ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      (∀ n : ℕ, loopScale n ≠ 0) ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      referenceMassSq 0 < referenceMassSq 1 ∧
      referenceMassSq 1 < referenceMassSq 2 := by
  refine ⟨muon_mass_value, muon_mass_pos, muon_heavier_than_electron,
    muon_ratio_bounds.1, muon_ratio_bounds.2, muon_reference_one,
    muon_prime_point.1, muon_prime_point.2.1, muon_prime_point.2.2.1,
    muon_prime_point.2.2.2, muon_bridge_exist, muon_seesaw_bridge,
    muon_bridge_commutator, muon_infinite_ext, muon_seqax, muon_tempd2,
    muon_stitch, muon_between_reference.1, muon_between_reference.2⟩

end Uroboraeus.Physics.Muon

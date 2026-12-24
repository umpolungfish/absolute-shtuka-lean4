import Imscribing.UroboraeusFyzziksDecomp.UroboraeusSterileNeutrino

/-!
# The electron (module 33)

Catalog entry `electron` ⟨𐑛𐑰𐑩𐑗𐑐𐑧𐑔𐑠𐑢𐑒𐑕𐑷⟩: the stable
first-generation charged lepton, spin one half, mass 0.511 MeV,
pointlike, coupled to electromagnetism and the weak interaction,
with no decay channels. Read O0/O0; FP distance 1.477, EP 1.2877.
FP promotes SEQAX; EP promotes PRIME_POINT, BRIDGE_COMM,
BRIDGE_EXIST, SEQAX.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point (Vandermonde nonzero, eigenvalues pairwise distinct)
with the electron at the zero coordinate. BRIDGE_COMM is the
nonvanishing position-momentum commutator of the muon-decay
probe operators. BRIDGE_EXIST is the existence of a nonzero
reference mass coordinate, and of a nonzero Dirac mass whose
seesaw scale reaches it. SEQAX is the two-step loop-scale
multiplication, the one-way sequential character of the stable
first generation.
-/

namespace Uroboraeus.Physics.Electron

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2

/-- The charged leptons: one per generation. -/
inductive ChargedKind | electron | muon | tau
  deriving DecidableEq, Fintype

theorem card_chargedKind : Fintype.card ChargedKind = 3 := by decide

/-- The electron mass in MeV, 511/1000. -/
def electronMassMeV : ℚ := 511 / 1000

theorem electron_mass_value : electronMassMeV = 511 / 1000 := rfl

theorem electron_mass_pos : 0 < electronMassMeV := by
  norm_num [electronMassMeV]

/-- One charged lepton in each of the three generations. -/
theorem charged_leptons_three_generations :
    (3 : ℕ) * 1 = Fintype.card ChargedKind := by
  rw [card_chargedKind]

/-- The charged leptons sit inside the six-lepton census. -/
theorem charged_within_leptons :
    Fintype.card ChargedKind + 3 = Fintype.card LeptonKind := by
  rw [card_chargedKind, card_leptonKind]

/-- The electron is generation zero, the lightest reference point. -/
theorem electron_reference_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem electron_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  ⟨massVandermonde_reference_ne, reference_eigenvalues_distinct⟩

/-- BRIDGE_EXIST: a nonzero mass coordinate exists in the sector. -/
theorem electron_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 := by
  refine ⟨1, one_ne_zero, ?_⟩
  simp [referenceMassSq]

/-- BRIDGE_EXIST at the seesaw scale: a nonzero Dirac mass whose
seesaw image is the reference mass squared at family 1. -/
theorem electron_seesaw_bridge :
    ∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1 :=
  ⟨1, one_ne_zero, seesawScale_reaches_reference 1 (by norm_num)⟩

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem electron_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- SEQAX: the two-step loop-scale multiplication. -/
theorem electron_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- SEQAX in the general two-step form. -/
theorem electron_seqax_two_step (n : ℕ) :
    loopScale (n + 2) = loopScale n * schwingerTerm ^ 2 :=
  loopScale_two_steps n

/-- TEMPD2: the two-step loop factor is nonzero, so the sequential
chain does not collapse. -/
theorem electron_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- STITCH_3: three generations, two leptons each. -/
theorem electron_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Stability: the electron mass coordinate is below the distinct
reference points, so no degeneracy channel opens between it and
the heavier families. -/
theorem electron_below_reference :
    electronMassMeV < referenceMassSq 1 := by
  have h1 : referenceMassSq 1 = (1 : ℝ) := by simp [referenceMassSq]
  rw [h1]
  norm_num [electronMassMeV]

/-- Capstone. -/
theorem electron_summary :
    Fintype.card ChargedKind = 3 ∧
      electronMassMeV = 511 / 1000 ∧
      0 < electronMassMeV ∧
      referenceMassSq 0 = 0 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
      (∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1) ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      electronMassMeV < referenceMassSq 1 := by
  refine ⟨card_chargedKind, electron_mass_value, electron_mass_pos,
    electron_reference_zero, electron_prime_point.1,
    electron_prime_point.2.1, electron_prime_point.2.2.1,
    electron_prime_point.2.2.2, electron_bridge_exist,
    electron_seesaw_bridge, electron_bridge_commutator, electron_seqax,
    electron_tempd2, electron_stitch, electron_below_reference⟩

end Uroboraeus.Physics.Electron

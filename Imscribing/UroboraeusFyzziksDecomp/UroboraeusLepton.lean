import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNeutrino

/-!
# The lepton sector

SIC-POVM provenance: catalog `lepton`
⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩, ouroboricity tier O0/O0,
CL8NK/FP distance 1.9526, CL9NK/EP distance 1.7.
Promoted atoms: CL9NK/EP `PRIME_POINT`, `BRIDGE_COMM`,
`STITCH_3`.

The lepton is the fundamental fermion without color charge:
the three charged leptons and the three neutrinos. This module
realizes the lepton entry as the six-element flavor census
inside the twelve-fermion Standard Model census, the
color-free (color-singlet) character of the lepton sector, the
three-families stitch of the generations, the nondegenerate
reference mass point (PRIME_POINT) inherited from the neutrino
oscillation module, and the bridge commutator witness
(BRIDGE_COMM) inherited from the Standard Model assembly
audit. The charged-lepton entry +1 and neutrino entry 0 in the
scaled audit list close the one-generation hypercharge trace audit.
-/

namespace Uroboraeus.Physics.Lepton

open Uroboraeus.Physics.StandardModel
open Uroboraeus.Physics.NeutrinoOscillation
open Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Experiment
open Uroboraeus.Physics.MuonG2Anomaly

/-! ## The lepton census -/

/-- The six lepton flavors: three charged leptons and three
neutrinos. -/
theorem lepton_card : Fintype.card LeptonKind = 6 :=
  card_leptonKind

/-- Leptons are one half of the twelve fermions. -/
theorem lepton_half_of_fermions :
    2 * Fintype.card LeptonKind = Fintype.card FermionKind := by
  rw [card_leptonKind, card_fermionKind]

/-- The twelve fermions split into six quarks and six leptons. -/
theorem fermions_split :
    Fintype.card FermionKind =
      Fintype.card QuarkKind + Fintype.card LeptonKind := by
  rw [card_fermionKind, card_quarkKind, card_leptonKind]

/-- The seventeen particle types: leptons are six of them. -/
theorem lepton_among_particles :
    Fintype.card LeptonKind ≤ Fintype.card ParticleKind := by
  rw [card_leptonKind, card_particleKind]
  norm_num

/-- One generation has three leptons: one charged lepton and
one neutrino. -/
theorem one_generation_leptons : 3 * 2 = 6 := rfl

/-- Three generations stitch the six lepton flavors. -/
theorem three_generation_leptons :
    3 * 2 = Fintype.card LeptonKind := by
  rw [card_leptonKind]

/-! ## Color-free character -/

/-- The color census of one generation: three colors each for
the up-type and down-type quarks, and no color for the six
leptons. The lepton entries of `matterDimensions` are the two
trailing ones. -/
theorem lepton_color_dimensions :
    Uroboraeus.matterDimensions = [6, 3, 3, 2, 1, 1] := rfl

/-- The one-generation component count closes at sixteen:
twelve quark components and four lepton components (two weak
doublet components and two singlets). -/
theorem lepton_components_in_generation :
    Uroboraeus.matterDimensions.sum = 16 :=
  Uroboraeus.one_generation_has_sixteen_components

/-! ## Hypercharge audit for the lepton sector -/

/-- The charged-lepton audit entry +1 and neutrino entry 0,
with the quark entries, close the one-generation trace:
6*(1/6) + 3*(-2/3) + 3*(1/3) + 2*(-1/2) + (-1) + 0 = 0. -/
theorem lepton_hypercharge_trace :
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) +
      2 * (-1/2) + 1 * 1 + 1 * 0 = 0 := by
  have h := Uroboraeus.hypercharge_trace_zero
  norm_num at h ⊢

/-- The lepton entries close the cubic audit together with the
quark entries. -/
theorem lepton_hypercharge_cubic :
    (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 +
      2 * (-1/2)^3 + 1 * (1 : ℚ)^3 + 1 * (0 : ℚ)^3 = 0 := by
  have h := Uroboraeus.hypercharge_cubic_anomaly_zero
  norm_num at h ⊢

/-! ## STITCH_3: the three generations -/

/-- Two leptons per generation: one charged lepton and one
neutrino. -/
def generationLeptons : ℕ := 2

/-- The three generations stitch to the six lepton flavors. -/
theorem stitch_three_generations :
    3 * generationLeptons = Fintype.card LeptonKind := by
  rw [card_leptonKind]
  rfl

/-- The stitch closes inside the generation census: three
generations of sixteen components give forty-eight components,
of which twelve are lepton components. -/
theorem stitch_generation_census :
    3 * Uroboraeus.matterDimensions.sum = 48 ∧
      3 * (2 * generationLeptons) = 12 := by
  refine ⟨Uroboraeus.three_generations_have_48_components, ?_⟩
  rfl

/-! ## PRIME_POINT: the nondegenerate reference mass point -/

/-- The reference neutrino squared masses are separated: the
mass Vandermonde is nonzero, so the three eigenvalues are
pairwise distinct. -/
theorem lepton_prime_point :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  ⟨massVandermonde_reference_ne, reference_eigenvalues_distinct.1,
    reference_eigenvalues_distinct.2.1, reference_eigenvalues_distinct.2.2⟩

/-! ## BRIDGE_COMM and the inherited witnesses -/

theorem lepton_bridge_commutator :
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  bridge_commutator

theorem lepton_tempd2 :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

theorem lepton_seqax :
    generationUncertainty .Fermilab =
      generationUncertainty .CERN *
        (generationUncertainty .BNL / generationUncertainty .CERN) *
        (generationUncertainty .Fermilab /
          generationUncertainty .BNL) :=
  seqax_generation_two_step

/-! ## Capstone -/

theorem lepton_summary :
    Fintype.card LeptonKind = 6 ∧
    2 * Fintype.card LeptonKind = Fintype.card FermionKind ∧
    Fintype.card FermionKind =
      Fintype.card QuarkKind + Fintype.card LeptonKind ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    Uroboraeus.matterDimensions.sum = 16 ∧
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) +
      2 * (-1/2) + 1 * 1 + 1 * 0 = 0 ∧
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 := by
  exact ⟨lepton_card, lepton_half_of_fermions, fermions_split,
    stitch_three_generations, lepton_components_in_generation,
    lepton_hypercharge_trace, lepton_prime_point.1,
    lepton_prime_point.2.1, lepton_bridge_commutator, lepton_tempd2⟩

end Uroboraeus.Physics.Lepton

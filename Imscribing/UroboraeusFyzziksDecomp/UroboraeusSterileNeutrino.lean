import Imscribing.UroboraeusFyzziksDecomp.UroboraeusLepton

/-!
# The sterile neutrino singlet extension

SIC-POVM provenance: catalog `sterile_neutrino`
⟨𐑛𐑶𐑩𐑗𐑐𐑧𐑔𐑝𐑢𐑓𐑙𐑷⟩, ouroboricity tier O0/O0,
CL8NK/FP distance 1.8476, CL9NK/EP distance 1.5021.
Promoted atoms: CL9NK/EP `PRIME_POINT`, `BRIDGE_COMM`,
`BRIDGE_EXIST`, `STITCH_3`.

The sterile neutrino is the hypothetical singlet neutrino that
does not interact via the weak force, a dark matter candidate.
Formally it is the one-element extension of the Standard Model
particle census: adjoining a single singlet type to the
seventeen types gives eighteen types, six active neutrinos
plus one sterile singlet gives seven neutrino flavors, and
the twelve gauge generators are unchanged. Its mass is
supplied by the seesaw scale, which is positive for nonzero
Dirac mass and reaches the reference light mass; the
nondegenerate reference mass point (PRIME_POINT), the bridge
commutator witness (BRIDGE_COMM), and the three-generation
stitch (STITCH_3) are inherited from the preceding modules.
-/

namespace Uroboraeus.Physics.SterileNeutrino

open Uroboraeus.Physics.StandardModel
open Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation
open Uroboraeus.Physics.MuonG2

/-! ## The singlet extension of the census -/

/-- The sterile singlet type: a single additional fermion
outside the seventeen Standard Model types. -/
inductive SterileKind where
  | singlet
deriving DecidableEq, Fintype

/-- The extended particle census: Standard Model types plus
the sterile singlet. -/
abbrev ExtendedParticleKind := ParticleKind ⊕ SterileKind

theorem card_sterileKind : Fintype.card SterileKind = 1 := by decide

/-- The extended census has eighteen types: seventeen plus
the singlet. -/
theorem card_extended_particleKind :
    Fintype.card ExtendedParticleKind = 18 := by decide

/-- The gauge census is untouched by the singlet: still twelve
generators. -/
theorem sterile_gauge_unchanged :
    totalGaugeGenerators = 12 ∧
      Fintype.card ExtendedParticleKind =
        Fintype.card ParticleKind + Fintype.card SterileKind := by
  rw [card_extended_particleKind, card_particleKind, card_sterileKind]
  exact ⟨totalGaugeGenerators_eq_twelve, by norm_num⟩

/-! ## Neutrino flavors with the singlet -/

/-- Six active neutrinos plus one sterile singlet give seven
neutrino flavors. -/
theorem neutrino_flavors_with_sterile :
    6 + Fintype.card SterileKind = 7 := by
  rw [card_sterileKind]

/-- The active lepton census is unchanged: six flavors, with
the singlet outside it. -/
theorem sterile_outside_active_census :
    Fintype.card LeptonKind = 6 ∧
      Fintype.card SterileKind = 1 ∧
      Fintype.card LeptonKind + Fintype.card SterileKind = 7 :=
  ⟨card_leptonKind, card_sterileKind, by
    rw [card_leptonKind, card_sterileKind]⟩

/-! ## PRIME_POINT: the nondegenerate reference mass point -/

/-- The reference squared masses are separated: the mass
Vandermonde is nonzero and the three eigenvalues are pairwise
distinct. -/
theorem sterile_prime_point :
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  ⟨massVandermonde_reference_ne, reference_eigenvalues_distinct⟩

/-! ## BRIDGE_EXIST: the seesaw mass of the singlet -/

/-- The seesaw scale at unit Dirac mass is positive. -/
theorem sterile_seesaw_pos : 0 < seesawScale 1 :=
  seesawScale_pos_of_ne one_ne_zero

/-- The seesaw scale reaches the reference light mass. -/
theorem sterile_seesaw_reaches : seesawScale 1 = referenceMassSq 1 :=
  seesawScale_reaches_reference 1 (by norm_num)

/-- There is a nonzero Dirac mass whose seesaw scale is the
reference light mass: the singlet bridge exists. -/
theorem sterile_bridge_exist :
    ∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1 :=
  ⟨1, one_ne_zero, sterile_seesaw_reaches⟩

/-! ## BRIDGE_COMM, STITCH_3, and TEMPD2 witnesses -/

theorem sterile_bridge_commutator :
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 :=
  bridge_commutator

/-- The three-generation stitch of the active leptons,
against which the singlet stands outside. -/
theorem sterile_stitch :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem sterile_tempd2 :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-! ## Capstone -/

theorem sterile_neutrino_summary :
    Fintype.card ExtendedParticleKind = 18 ∧
    Fintype.card SterileKind = 1 ∧
    totalGaugeGenerators = 12 ∧
    6 + Fintype.card SterileKind = 7 ∧
    Fintype.card LeptonKind = 6 ∧
    0 < seesawScale 1 ∧
    (∃ mD : ℝ, mD ≠ 0 ∧ seesawScale mD = referenceMassSq 1) ∧
    Uroboraeus.Physics.Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 ∧
    Uroboraeus.Physics.MuonDecay.positionOperator *
      Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
      Uroboraeus.Physics.MuonDecay.positionOperator ≠ 0 ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 := by
  exact ⟨card_extended_particleKind, card_sterileKind,
    totalGaugeGenerators_eq_twelve, neutrino_flavors_with_sterile,
    card_leptonKind, sterile_seesaw_pos, sterile_bridge_exist,
    sterile_prime_point.1, sterile_prime_point.2.1,
    sterile_prime_point.2.2.1, sterile_prime_point.2.2.2,
    sterile_bridge_commutator, sterile_stitch, sterile_tempd2⟩

end Uroboraeus.Physics.SterileNeutrino

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusMuonHGen

/-!
# Tau with the H generation marker (module 41)

Catalog entry `tau_H_gen` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑖𐑙𐑷⟩: the tau
re-encoded with the H_turntwo marker as the gen-3 tag on the
canonical lepton tuple. The marker steps the chirality axis
again: memoryless (electron) to one step (muon) to two steps
(tau), the two-step nested read the TEMPD2 atom names. Both
distances shorten further (FP 1.9526 to 1.7615, EP 1.7 to
1.4766): the ladder of markers tracks the generation ladder
itself, each rung registering the decay character of its
generation. Read O0/O0. FP promotes TEMPD2; EP promotes
PRIME_POINT, BRIDGE_COMM, STITCH_3, TEMPD2.

Native realizations: PRIME_POINT is the nondegenerate reference
mass point with the tagged tau at coordinate two. TEMPD2 is the
two-step loop factor: schwingerTerm^2 is nonzero and the loop
scale at two steps is the scale at zero times that factor, the
two-step nested membership read. BRIDGE_COMM is the nonvanishing
probe commutator. STITCH_3 is the three-generation census the
tau closes. The gen-3 content is the tau mass 1777 MeV and the
tau survival probability 1457/3536 at the Horn point.
-/

namespace Uroboraeus.Physics.TauHGen

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Muon
open Uroboraeus.Physics.Tau Uroboraeus.Physics.PMNSMatrix

/-- H tags generation 3, at reference coordinate two. -/
theorem hgen_tau_reference_two : referenceMassSq 2 = 4 := by
  simp [referenceMassSq]

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem hgen_tau_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- The two-step ladder: the tau coordinate is distinct from
both lower coordinates, a step on from each. -/
theorem hgen_tau_two_step :
    referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 := by
  constructor <;> simp [referenceMassSq]

/-- TEMPD2: the two-step loop factor does not vanish. -/
theorem hgen_tau_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- TEMPD2 in scale form: two steps multiply the scale. -/
theorem hgen_tau_tempd2_scale :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem hgen_tau_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each. -/
theorem hgen_tau_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The tagged gen-3 lepton is the tau: mass 1777 MeV, heavier
than the muon. -/
theorem hgen_tau_mass :
    tauMassMeV = 1777 ∧ muonMassMeV < tauMassMeV :=
  ⟨tau_mass_value, tau_heavier_than_muon⟩

/-- The tau survival probability at the Horn point: 1457/3536. -/
theorem hgen_tau_survival : entryProb 2 2 = 1457 / 3536 := entryProb_22

/-- SEQAX: the two-step loop-scale multiplication. -/
theorem hgen_tau_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- Capstone. -/
theorem tau_h_gen_summary :
    referenceMassSq 2 = 4 ∧
      referenceMassSq 2 ≠ referenceMassSq 1 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      tauMassMeV = 1777 ∧
      muonMassMeV < tauMassMeV ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind ∧
      entryProb 2 2 = 1457 / 3536 :=
  ⟨hgen_tau_reference_two, hgen_tau_two_step.1, hgen_tau_two_step.2,
    hgen_tau_tempd2, hgen_tau_tempd2_scale, tau_mass_value,
    tau_heavier_than_muon, hgen_tau_prime_point.1,
    hgen_tau_prime_point.2.1, hgen_tau_prime_point.2.2.1,
    hgen_tau_prime_point.2.2.2, hgen_tau_bridge_commutator,
    hgen_tau_stitch, hgen_tau_survival⟩

end Uroboraeus.Physics.TauHGen

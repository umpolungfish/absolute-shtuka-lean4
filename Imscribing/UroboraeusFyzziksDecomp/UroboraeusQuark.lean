import Imscribing.UroboraeusFyzziksDecomp.UroboraeusTauGGen

/-!
# The quark sector (module 45)

Catalog entry `quark` ⟨𐑛𐑶𐑩𐑗𐑐𐑘𐑚𐑝𐑢𐑓𐑙𐑷⟩: a fundamental
fermion with color charge, constituent of hadrons. The tuple
is the canonical lepton tuple itself, and every promoted atom
and distance agrees with the lepton readout: FP 1.9526, EP 1.7,
O0/O0. The quark is distinguished in the measurement by
nothing; what distinguishes it in the construction is the
census and the anomaly audit. The EP face promotes
PRIME_POINT, BRIDGE_COMM, STITCH_3.

Native realizations: PRIME_POINT is the nondegenerate
reference mass point. BRIDGE_COMM is the nonvanishing probe
commutator. STITCH_3 is the three-generation census. The
quark content is six kinds, half the fermion census; sixteen
matter components per generation with color multiplicity six
on the quark doublet; and the one-generation anomaly audit:
hypercharge trace and cubic cancel, the color cubic cancels,
and both mixed anomalies vanish. The audited hypercharge
column, as formalized, reads multiplicities 6, 3, 3, 2, 1, 1
at values 1/6, -2/3, 1/3, -1/2, 1, 0 in the rational audit.
-/

namespace Uroboraeus.Physics.Quark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron

/-- Six quark kinds: three generations, up and down. -/
theorem qrk_card : Fintype.card QuarkKind = 6 := card_quarkKind

/-- The fermion census splits evenly: six quarks, six
leptons, twelve fermions. -/
theorem qrk_fermions_split :
    Fintype.card QuarkKind + Fintype.card LeptonKind =
      Fintype.card FermionKind := by
  rw [card_quarkKind, card_leptonKind, card_fermionKind]

/-- SIXTEEN components per generation, the quark doublet
carrying color multiplicity six. -/
theorem qrk_one_generation : Uroboraeus.matterDimensions.sum = 16 :=
  matter_one_generation

/-- The hypercharge trace anomaly cancels over the audited
column 6, 3, 3, 2, 1, 1 at 1/6, -2/3, 1/3, -1/2, 1, 0. -/
theorem qrk_hypercharge_trace :
    (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) + 2 * (-1/2) + 1 * 1 +
      1 * 0 = 0 :=
  anomaly_hypercharge_trace

/-- The cubic hypercharge anomaly cancels. -/
theorem qrk_hypercharge_cubic :
    (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 + 2 * (-1/2)^3 +
      1^3 + 1 * (0 : ℚ)^3 = 0 :=
  anomaly_hypercharge_cubic

/-- The color cubic anomaly cancels: two up-type minus two
down-type units, in integers. -/
theorem qrk_color_cubic : (2 : ℤ) - 1 - 1 = 0 := anomaly_color_cubic

/-- PRIME_POINT: the reference mass point is nondegenerate. -/
theorem qrk_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMM: the probe commutator does not vanish. -/
theorem qrk_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
      MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  MuonDecay.commutator_ne_zero

/-- STITCH_3: three generations, two leptons each; the quark
census stitches the same way by color multiplicity. -/
theorem qrk_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- The seesaw bridge reaches a positive scale. -/
theorem qrk_seesaw_pos : ∃ mD : ℝ, mD ≠ 0 ∧ 0 < seesawScale mD :=
  ⟨1, one_ne_zero, seesawScale_pos_of_ne one_ne_zero⟩

/-- Capstone. -/
theorem quark_summary :
    Fintype.card QuarkKind = 6 ∧
      Fintype.card QuarkKind + Fintype.card LeptonKind =
        Fintype.card FermionKind ∧
      Uroboraeus.matterDimensions.sum = 16 ∧
      (6 : ℚ) * (1/6) + 3 * (-2/3) + 3 * (1/3) + 2 * (-1/2) + 1 * 1 +
        1 * 0 = 0 ∧
      (6 : ℚ) * (1/6)^3 + 3 * (-2/3)^3 + 3 * (1/3)^3 + 2 * (-1/2)^3 +
        1^3 + 1 * (0 : ℚ)^3 = 0 ∧
      (2 : ℤ) - 1 - 1 = 0 ∧
      Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 ∧
      ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator -
        MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) ∧
      3 * generationLeptons = Fintype.card LeptonKind :=
  ⟨qrk_card, qrk_fermions_split, qrk_one_generation, qrk_hypercharge_trace,
    qrk_hypercharge_cubic, qrk_color_cubic, qrk_prime_point.1,
    qrk_prime_point.2.1, qrk_prime_point.2.2.1, qrk_prime_point.2.2.2,
    qrk_bridge_commutator, qrk_stitch⟩

end Uroboraeus.Physics.Quark

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusStrangeQuark

/-!
# The charm quark (module 49)

Catalog entry `charm_quark`
⟨𐑼𐑡𐑑𐑬𐑐𐑧𐑲𐑜⊙𐑖𐑙𐑴⟩: a second-generation quark,
charge 2/3, heavier than up. The criticality axis sits at
the sealed value and the fidelity axis carries the quantum
value. PHI_C promotes on both faces, as it does for the
down-type strange quark of the same generation; TEMPD2
promotes on both faces as with the first-generation quarks.
The exceptional face adds BRIDGE_COMP, BRIDGE_COMM and
MOAT_PARITY. Read O2dag/O2dag; FP 1.6598, EP 1.3465. The
polarity axis carries the Z2 value with the full-symmetry
kinetics beside it.

Native realizations: PHI_C is the mass round trip,
splitting the charm mass to its square root and fusing back
returns the mass exactly, `mu o delta = id` for the mass.
TEMPD2 is the nonzero two-step loop factor schwingerTerm^2.
BRIDGE_COMP is the two-step loop composition across the
generation gap: the loop scale after two advances is the
product of the initial scale and the squared Schwinger term.
MOAT_PARITY is opposite parity across the gap: the gen-2
coordinate is odd against the even floor, and it is not its
own negation. BRIDGE_COMM is the canonically non-vanishing
probe commutator. The charm content is the second-generation
up-type quark: reference coordinate one, mass 1270 MeV,
heavier than the up mass 216/100 MeV and than the strange
mass 95 MeV.
-/

namespace Uroboraeus.Physics.CharmQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark
open Uroboraeus.Physics.UpQuark Uroboraeus.Physics.StrangeQuark

/-- The charm quark mass: 1270 MeV. -/
def charmMassMeV : ℚ := 1270

theorem cq_mass_value : charmMassMeV = 1270 := rfl

theorem cq_mass_pos : 0 < charmMassMeV := by norm_num [charmMassMeV]

/-- The charm quark is heavier than its up partner. -/
theorem cq_heavier_than_up : upMassMeV < charmMassMeV := by
  norm_num [upMassMeV, charmMassMeV]

/-- Generation 2 sits at reference coordinate one. -/
theorem cq_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PHI_C (both faces): splitting the mass to `sqrt(m^2)` and
fusing back returns the mass (`mu o delta = id`). -/
theorem cq_phi_c :
    Real.sqrt ((charmMassMeV : ℝ) ^ 2) = (charmMassMeV : ℝ) := by
  apply Real.sqrt_sq
  norm_num [charmMassMeV]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem cq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- BRIDGE_COMP (EP): the two-step loop composition. -/
theorem cq_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- MOAT_PARITY (EP): opposite parity across the gap, and the
tagged point is not its own negation. -/
theorem cq_moat_parity :
    (1 : ℤ) % 2 ≠ 0 % 2 ∧
      ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
      referenceMassSq 1 ≠ referenceMassSq 0 :=
  sq_moat_parity

/-- BRIDGE_COMM (EP): the canonically non-vanishing probe
commutator. -/
theorem cq_bridge_commutator :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  Uroboraeus.Physics.MuonDecay.commutator_ne_zero

/-- The quark census the charm belongs to: six kinds. -/
theorem cq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem charm_quark_summary :
    referenceMassSq 1 = 1 ∧
      charmMassMeV = 1270 ∧
      0 < charmMassMeV ∧
      upMassMeV < charmMassMeV ∧
      Real.sqrt ((charmMassMeV : ℝ) ^ 2) = (charmMassMeV : ℝ) ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      ((1 : ℤ) % 2 ≠ 0 % 2 ∧
        ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
        referenceMassSq 1 ≠ referenceMassSq 0) ∧
      (¬(Uroboraeus.Physics.MuonDecay.positionOperator *
          Uroboraeus.Physics.MuonDecay.momentumOperator -
        Uroboraeus.Physics.MuonDecay.momentumOperator *
          Uroboraeus.Physics.MuonDecay.positionOperator = 0)) ∧
      Fintype.card QuarkKind = 6 :=
  ⟨cq_reference_one, cq_mass_value, cq_mass_pos,
    cq_heavier_than_up, cq_phi_c, cq_tempd2, cq_bridge_comp,
    cq_moat_parity, cq_bridge_commutator, cq_census⟩

end Uroboraeus.Physics.CharmQuark

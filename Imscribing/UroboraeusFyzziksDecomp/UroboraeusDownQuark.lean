import Imscribing.UroboraeusFyzziksDecomp.UroboraeusUpQuark

/-!
# The down quark (module 47)

Catalog entry `down_quark` ⟨𐑼𐑥𐑑𐑿𐑞𐑘𐑲𐑜𐑢𐑖𐑙𐑴⟩: a light
quark, charge -1/3, constituent of protons and neutrons. The
two-step chirality axis promotes TEMPD2 on both faces, as
with the up. The exceptional face differs from the up face:
MOAT_CROSS and BRIDGE_COMP promote, and BRIDGE_COMM and
STITCH_3 do not. Read O0/O0; FP 1.5481, EP 1.5408, the two
faces nearly equidistant. The topology axis sits at the
bowtie value and the fidelity axis at the thermal value.

Native realizations: TEMPD2 is the nonzero two-step loop
factor schwingerTerm^2. MOAT_CROSS is the separation of the
dispersive and lattice HVP intervals by the witness: the
crossing without a meeting. BRIDGE_COMP is the composition
of two loop steps, the depth-two scale factoring through
depth zero. The down content is the heavier partner of the
up: coordinate one, mass 47/10 MeV, positive and heavier than
the up floor mass 216/100 MeV.
-/

namespace Uroboraeus.Physics.DownQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark
open Uroboraeus.Physics.UpQuark Uroboraeus.Physics.LatticeHVP
open Uroboraeus.Physics.MuonG2Anomaly

/-- The down quark mass: 47/10 MeV. -/
def downMassMeV : ℚ := 47 / 10

theorem dnq_mass_value : downMassMeV = 47 / 10 := rfl

theorem dnq_mass_pos : 0 < downMassMeV := by norm_num [downMassMeV]

/-- The down quark is heavier than its up partner. -/
theorem dnq_heavier_than_up : upMassMeV < downMassMeV := by
  norm_num [upMassMeV, downMassMeV]

/-- The down quark sits at reference coordinate one, above the
up floor. -/
theorem dnq_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem dnq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- MOAT_CROSS (EP): the dispersive and lattice intervals are
separated by the witness, a crossing without a meeting. -/
theorem dnq_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  moat_cross_witness

/-- BRIDGE_COMP (EP): two loop steps compose, the depth-two
scale factors through depth zero. -/
theorem dnq_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- The quark census the down belongs to: six kinds. -/
theorem dnq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem down_quark_summary :
    referenceMassSq 1 = 1 ∧
      downMassMeV = 47 / 10 ∧
      0 < downMassMeV ∧
      upMassMeV < downMassMeV ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
        (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y)) ∧
      loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
      Fintype.card QuarkKind = 6 :=
  ⟨dnq_reference_one, dnq_mass_value, dnq_mass_pos,
    dnq_heavier_than_up, dnq_tempd2, dnq_moat_cross, dnq_bridge_comp,
    dnq_census⟩

end Uroboraeus.Physics.DownQuark

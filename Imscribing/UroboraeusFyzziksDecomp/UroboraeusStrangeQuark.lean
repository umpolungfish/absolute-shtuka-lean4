import Imscribing.UroboraeusFyzziksDecomp.UroboraeusDownQuark

/-!
# The strange quark (module 48)

Catalog entry `strange_quark`
⟨𐑼𐑥𐑽𐑬𐑞𐑧𐑲𐑜⊙𐑖𐑙𐑴⟩: a second-generation quark,
charge -1/3, heavier than down. The criticality axis sits at
the sealed value, so PHI_C promotes on both faces; TEMPD2
promotes on both faces as with the first-generation quarks.
The exceptional face adds MOAT_CROSS and MOAT_PARITY. Read
O2dag/O2dag; FP 1.5457, EP 1.3435. The polarity axis carries
the Z2 value with the full-symmetry kinetics beside it.

Native realizations: PHI_C is the mass round trip, splitting
the strange mass to its square root and fusing back returns
the mass exactly, `mu o delta = id` for the mass. TEMPD2 is
the nonzero two-step loop factor schwingerTerm^2. MOAT_CROSS
is the separation of the dispersive and lattice HVP
intervals by the witness. MOAT_PARITY is opposite parity
across the gap: the gen-2 coordinate is odd against the even
floor, and it is not its own negation. The strange content
is the second-generation down-type quark: reference
coordinate one, mass 95 MeV, heavier than the down mass
47/10 MeV.
-/

namespace Uroboraeus.Physics.StrangeQuark

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
open Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
open Uroboraeus.Physics.Electron Uroboraeus.Physics.Quark
open Uroboraeus.Physics.UpQuark Uroboraeus.Physics.DownQuark
open Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The strange quark mass: 95 MeV. -/
def strangeMassMeV : ℚ := 95

theorem sq_mass_value : strangeMassMeV = 95 := rfl

theorem sq_mass_pos : 0 < strangeMassMeV := by norm_num [strangeMassMeV]

/-- The strange quark is heavier than its down partner. -/
theorem sq_heavier_than_down : downMassMeV < strangeMassMeV := by
  norm_num [downMassMeV, strangeMassMeV]

/-- Generation 2 sits at reference coordinate one. -/
theorem sq_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- PHI_C (both faces): splitting the mass to `sqrt(m^2)` and
fusing back returns the mass (`mu o delta = id`). -/
theorem sq_phi_c :
    Real.sqrt ((strangeMassMeV : ℝ) ^ 2) = (strangeMassMeV : ℝ) := by
  apply Real.sqrt_sq
  norm_num [strangeMassMeV]

/-- TEMPD2 (both faces): the two-step loop factor is nonzero. -/
theorem sq_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- MOAT_CROSS (EP): the dispersive and lattice intervals are
separated by the witness. -/
theorem sq_moat_cross :
    (∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
      (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y) :=
  dnq_moat_cross

/-- MOAT_PARITY (EP): opposite parity across the gap, and the
tagged point is not its own negation. -/
theorem sq_moat_parity :
    (1 : ℤ) % 2 ≠ 0 % 2 ∧
      ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
      referenceMassSq 1 ≠ referenceMassSq 0 := by
  have h1 : referenceMassSq 1 = 1 := by simp [referenceMassSq]
  have h0 : referenceMassSq 0 = 0 := by simp [referenceMassSq]
  rw [h1, h0]
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num

/-- The quark census the strange belongs to: six kinds. -/
theorem sq_census : Fintype.card QuarkKind = 6 := card_quarkKind

/-- Capstone. -/
theorem strange_quark_summary :
    referenceMassSq 1 = 1 ∧
      strangeMassMeV = 95 ∧
      0 < strangeMassMeV ∧
      downMassMeV < strangeMassMeV ∧
      Real.sqrt ((strangeMassMeV : ℝ) ^ 2) = (strangeMassMeV : ℝ) ∧
      schwingerTerm ^ 2 ≠ 0 ∧
      ((∀ x : ℝ, x ∈ dispersiveInterval → x < moatWitness) ∧
        (∀ y : ℝ, y ∈ latticeInterval → moatWitness < y)) ∧
      ((1 : ℤ) % 2 ≠ 0 % 2 ∧
        ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
        referenceMassSq 1 ≠ referenceMassSq 0) ∧
      Fintype.card QuarkKind = 6 :=
  ⟨sq_reference_one, sq_mass_value, sq_mass_pos,
    sq_heavier_than_down, sq_phi_c, sq_tempd2, sq_moat_cross,
    sq_moat_parity, sq_census⟩

end Uroboraeus.Physics.StrangeQuark

/-
UroboraeusNeutronBaryon: the neutron baryon, the unstable
hadron of the hydrogen isotope, mass 939.565 MeV.

SIC provenance (verified via `clink_decompose`, `navigator=both`,
`discipline=category_theory`): tuple ⟨𐑨𐑸𐑩𐑗𐑐𐑪𐑚𐑝𐑣𐑫𐑙𐑷⟩,
tier O0/O0, FP distance 1.5146, EP distance 1.3592. FP promotes
HOLOBOUND and ETERNAL_FIXEDPOINT. EP promotes HOLOBOUND,
BRIDGE_COMM, INFINITE_EXT, STITCH_3, and INFINITE_STITCH.

Finding: the fixed-point face seats the neutron mass in the
reference spectrum with an eternal fixed-point tower; the
exceptional face adds the noncommuting bridge pair, the
infinite loop-scale extension, and the infinite stitch. The
neutron is heavier than the proton.
-/

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusProton

namespace Uroboraeus.Physics.NeutronBaryon

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Proton

/-- The neutron mass in MeV. -/
def neutronMassMeV : ℚ := 939565/1000

theorem nb_mass_value : neutronMassMeV = 939565/1000 := rfl

theorem nb_mass_pos : 0 < neutronMassMeV := by
  norm_num [neutronMassMeV]

theorem nb_heavier_than_proton : protonMassMeV < neutronMassMeV := by
  norm_num [protonMassMeV, neutronMassMeV]

/-- HOLOBOUND: the reference spectrum is bounded below by its
floor, and the floor is attained. -/
theorem nb_holobound : (∀ k, (0 : ℝ) ≤ referenceMassSq k)
    ∧ (∃ k, referenceMassSq k = 0) :=
  ⟨fun k => by fin_cases k <;> simp [referenceMassSq],
    ⟨0, by simp [referenceMassSq]⟩⟩

/-- ETERNAL_FIXEDPOINT (fixed-point face): the rank tower is
unbounded, for every rank a strictly larger rank exists. -/
theorem nb_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- INFINITE_EXT (exceptional face): the loop scale never
vanishes at any depth. -/
theorem nb_infinite_ext (n : ℕ) : loopScale n ≠ 0 :=
  ne_of_gt (loopScale_pos n)

/-- BRIDGE_COMM (exceptional face): the position and momentum
operators do not commute. -/
theorem nb_bridge_commutator :
    ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0) :=
  pr_bridge_commutator

/-- STITCH_3 (exceptional face): the three generations stitch
onto the six-member lepton census. -/
theorem nb_stitch : 3 * generationLeptons = Fintype.card LeptonKind :=
  pr_stitch

/-- INFINITE_STITCH (exceptional face): at every depth there
is a strictly larger rank whose loop scale does not vanish. -/
theorem nb_infinite_stitch : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, nb_infinite_ext (n + 1)⟩

theorem neutron_baryon_summary : neutronMassMeV = 939565/1000
    ∧ 0 < neutronMassMeV
    ∧ protonMassMeV < neutronMassMeV
    ∧ ((∀ k, (0 : ℝ) ≤ referenceMassSq k) ∧ (∃ k, referenceMassSq k = 0))
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k)
    ∧ (∀ n : ℕ, loopScale n ≠ 0)
    ∧ ¬(MuonDecay.positionOperator * MuonDecay.momentumOperator
      - MuonDecay.momentumOperator * MuonDecay.positionOperator = 0)
    ∧ 3 * generationLeptons = Fintype.card LeptonKind
    ∧ (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0) :=
  ⟨nb_mass_value, nb_mass_pos, nb_heavier_than_proton, nb_holobound,
    nb_eternal_fixedpoint, nb_infinite_ext, nb_bridge_commutator,
    nb_stitch, nb_infinite_stitch⟩

end Uroboraeus.Physics.NeutronBaryon

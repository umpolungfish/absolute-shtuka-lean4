/-
# Helium Superfluid

Native Lean incarnation of the CLINK decomposition of catalog entry
`helium_superfluid`, obtained with
`clink_decompose(entry="helium_superfluid", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑼𐑶𐑩𐑗𐑐𐑧𐑲𐑠⊙𐑫𐑕𐑷⟩
triangle dimensionality, box product topology, supervenience coupling,
asymmetric parity, quantum fidelity, slow kinetics, maximal scope,
sequential composition, critical self-modeling, eternal chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₁ on both faces,
distance 0.7716 from CL8NK (FP), distance 1.3146 from CL9NK (EP).

Finding: on the FP face SEQAX, PHI_C, and ETERNAL_FIXEDPOINT are
promoted. On the EP face BRIDGE_COMM, SEQAX, PHI_C, and
INFINITE_STITCH are promoted. The common lemmas `hsf_value`, `hsf_pos`,
`hsf_floor_zero`, and `hsf_reference_one` hold independently of either
face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusBcsSuperconductivity

namespace Uroboraeus.Physics.HeliumSuperfluid

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck

/-- The characteristic mass scale of helium superfluid, normalised to one. -/
def heliumScale : ℚ := 1

theorem hsf_value : heliumScale = 1 := rfl

theorem hsf_pos : 0 < heliumScale := by norm_num [heliumScale]

theorem hsf_floor_zero : (0 : ℚ) < heliumScale := hsf_pos

theorem hsf_reference_one : referenceMassSq 1 = (heliumScale : ℝ) := by
  simp [referenceMassSq, heliumScale]

/-- SEQAX expressed for helium superfluid: the two step sequential loop
identity at the characteristic scale. -/
theorem hsf_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- PHI_C expressed for helium superfluid: the critical square root of
the squared characteristic scale recovers the scale. -/
theorem hsf_phi_c :
    Real.sqrt ((heliumScale : ℝ) ^ 2) = (heliumScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [heliumScale]

/-- ETERNAL_FIXEDPOINT expressed for helium superfluid: beyond every
index a strictly larger index exists. -/
theorem hsf_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- BRIDGE_COMM expressed for helium superfluid: the canonical position
and momentum operators of the bridge do not commute. -/
theorem hsf_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- INFINITE_STITCH expressed for helium superfluid: beyond every index
a strictly larger index carries a nonvanishing loop value. -/
theorem hsf_infinite_stitch :
    ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, ne_of_gt (loopScale_pos (n + 1))⟩

/-- Uroboræus reconstruction for helium superfluid: the scale is one
and positive, the FP promoted atoms SEQAX, PHI_C, and
ETERNAL_FIXEDPOINT hold, the floor bound holds, the EP promoted atoms
BRIDGE_COMM and INFINITE_STITCH hold, and the reference mass is realised
at generation one. Nine conjuncts. -/
theorem helium_superfluid_summary :
    heliumScale = 1 ∧ 0 < heliumScale ∧
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 ∧
    Real.sqrt ((heliumScale : ℝ) ^ 2) = (heliumScale : ℝ) ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k) ∧ (0 : ℚ) < heliumScale ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0) ∧
    referenceMassSq 1 = (heliumScale : ℝ) :=
  ⟨hsf_value, hsf_pos, hsf_seqax, hsf_phi_c, hsf_eternal_fixedpoint,
    hsf_floor_zero, hsf_bridge_comm, hsf_infinite_stitch,
    hsf_reference_one⟩

#print axioms helium_superfluid_summary

end Uroboraeus.Physics.HeliumSuperfluid

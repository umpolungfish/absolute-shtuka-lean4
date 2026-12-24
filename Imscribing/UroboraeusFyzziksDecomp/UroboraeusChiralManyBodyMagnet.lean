/-
# Chiral Many Body Magnet

Native Lean incarnation of the CLINK decomposition of catalog entry
`chiral_many_body_magnet`, obtained with
`clink_decompose(entry="chiral_many_body_magnet", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑨𐑥𐑩𐑗𐑱𐑪𐑚𐑝𐑣𐑫𐑕𐑷⟩
triangle dimensionality, crossing topology, supervenience coupling,
asymmetric parity, classical fidelity, moderate kinetics, local scope,
conjunctive composition, supercritical self-modeling, eternal chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 1.6413 from CL8NK (FP), distance 1.3219 from CL9NK (EP).

Finding: on the FP face ETERNAL_FIXEDPOINT is promoted. On the EP face
MOAT_CROSS, INFINITE_EXT, STITCH_3, and INFINITE_STITCH are promoted.
The common lemmas `cmm_value`, `cmm_pos`, `cmm_floor_zero`, and
`cmm_reference_one` hold independently of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusCarbonFerromagnetism

namespace Uroboraeus.Physics.ChiralManyBodyMagnet

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic mass scale of the chiral many body magnet,
normalised to one. -/
def chiralScale : ℚ := 1

theorem cmm_value : chiralScale = 1 := rfl

theorem cmm_pos : 0 < chiralScale := by norm_num [chiralScale]

theorem cmm_floor_zero : (0 : ℚ) < chiralScale := cmm_pos

theorem cmm_reference_one : referenceMassSq 1 = (chiralScale : ℝ) := by
  simp [referenceMassSq, chiralScale]

/-- ETERNAL_FIXEDPOINT expressed for the chiral many body magnet:
beyond every index a strictly larger index exists. -/
theorem cmm_eternal_fixedpoint : ∀ n : ℕ, ∃ k : ℕ, n < k :=
  fun n => ⟨n + 1, Nat.lt_succ_self n⟩

/-- MOAT_CROSS expressed for the chiral many body magnet: every point
of the dispersive interval lies below the moat witness and every point
of the lattice interval lies above it. -/
theorem cmm_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness) ∧
    (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- INFINITE_EXT expressed for the chiral many body magnet: every
generation loop value is nonvanishing. -/
theorem cmm_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- STITCH_3 expressed for the chiral many body magnet: three copies of
the generation lepton mass exhaust the three lepton kinds. -/
theorem cmm_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- INFINITE_STITCH expressed for the chiral many body magnet: beyond
every index a strictly larger index carries a nonvanishing loop value. -/
theorem cmm_infinite_stitch :
    ∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0 :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, ne_of_gt (loopScale_pos (n + 1))⟩

/-- Uroboræus reconstruction for the chiral many body magnet: the scale
is one and positive, the FP promoted atom ETERNAL_FIXEDPOINT holds, the
floor bound holds, the EP promoted atoms MOAT_CROSS, INFINITE_EXT,
STITCH_3, and INFINITE_STITCH hold, and the reference mass is realised
at generation one. Nine conjuncts. -/
theorem chiral_many_body_magnet_summary :
    chiralScale = 1 ∧ 0 < chiralScale ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k) ∧ (0 : ℚ) < chiralScale ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness) ∧
      (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    (∀ n : ℕ, loopScale n ≠ 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    (∀ n : ℕ, ∃ k : ℕ, n < k ∧ loopScale k ≠ 0) ∧
    referenceMassSq 1 = (chiralScale : ℝ) :=
  ⟨cmm_value, cmm_pos, cmm_eternal_fixedpoint, cmm_floor_zero,
    cmm_moat_cross, cmm_infinite_ext, cmm_stitch_3, cmm_infinite_stitch,
    cmm_reference_one⟩

#print axioms cmm_value
#print axioms cmm_pos
#print axioms cmm_floor_zero
#print axioms cmm_reference_one
#print axioms cmm_eternal_fixedpoint
#print axioms cmm_moat_cross
#print axioms cmm_infinite_ext
#print axioms cmm_stitch_3
#print axioms cmm_infinite_stitch
#print axioms chiral_many_body_magnet_summary

end Uroboraeus.Physics.ChiralManyBodyMagnet

/-
# Neutron Star

Native Lean incarnation of the CLINK decomposition of catalog entry
`neutron_star`, obtained with
`clink_decompose(entry="neutron_star", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑨𐑰𐑩𐑗𐑐𐑧𐑲𐑝𐑢𐑖𐑳𐑷⟩
triangle dimensionality, inclusion topology, supervenience coupling,
asymmetric parity, quantum fidelity, slow kinetics, maximal scope,
conjunctive composition, subcritical self-modeling, two-step chirality,
many heterogeneous stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 1.4753 from CL8NK (FP), distance 1.0476 from CL9NK (EP).

Finding: on the FP face TEMPD2 is promoted. On the EP face BRIDGE_COMM,
STITCH_3, TEMPD2, and MOAT_BRIDGE_TYPE are promoted. The common lemmas
`ns_value`, `ns_pos`, `ns_floor_zero`, and `ns_reference_one` hold
independently of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusChiralManyBodyMagnet

namespace Uroboraeus.Physics.NeutronStar

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic mass scale of the neutron star, normalised to one. -/
def neutronStarScale : ℚ := 1

theorem ns_value : neutronStarScale = 1 := rfl

theorem ns_pos : 0 < neutronStarScale := by norm_num [neutronStarScale]

theorem ns_floor_zero : (0 : ℚ) < neutronStarScale := ns_pos

theorem ns_reference_one : referenceMassSq 1 = (neutronStarScale : ℝ) := by
  simp [referenceMassSq, neutronStarScale]

/-- TEMPD2 expressed for the neutron star: the squared Schwinger term
does not vanish. -/
theorem ns_tempd2 : schwingerTerm ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ne_of_gt schwingerTerm_pos)

/-- BRIDGE_COMM expressed for the neutron star: the canonical position
and momentum operators of the bridge do not commute. -/
theorem ns_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- STITCH_3 expressed for the neutron star: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem ns_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE expressed for the neutron star: a witness sits
strictly between the dispersive interval and the lattice interval. -/
theorem ns_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧
      (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Uroboræus reconstruction for the neutron star: the scale is one and
positive, the FP promoted atom TEMPD2 holds, the floor bound holds, the
EP promoted atoms BRIDGE_COMM, STITCH_3, and MOAT_BRIDGE_TYPE hold, and
the reference mass is realised at generation one. Eight conjuncts. -/
theorem neutron_star_summary :
    neutronStarScale = 1 ∧ 0 < neutronStarScale ∧
    schwingerTerm ^ 2 ≠ 0 ∧ (0 : ℚ) < neutronStarScale ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧
      (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = (neutronStarScale : ℝ) :=
  ⟨ns_value, ns_pos, ns_tempd2, ns_floor_zero, ns_bridge_comm,
    ns_stitch_3, ns_moat_bridge_type, ns_reference_one⟩

#print axioms neutron_star_summary

end Uroboraeus.Physics.NeutronStar

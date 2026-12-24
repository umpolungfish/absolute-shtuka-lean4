/-
# Magnetar

Native Lean incarnation of the CLINK decomposition of catalog entry
`magnetar`, obtained with
`clink_decompose(entry="magnetar", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑼𐑥𐑩𐑬𐑐𐑘𐑔𐑝𐑣𐑒𐑕𐑭⟩
triangle dimensionality, crossing topology, supervenience coupling,
partial parity, quantum fidelity, fast kinetics, mesoscale scope,
conjunctive composition, supercritical self-modeling, one-step chirality,
many identical stoichiometry, integer winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 1.5872 from CL8NK (FP), distance 1.2814 from CL9NK (EP).

Finding: on the FP face ZWIND is promoted. On the EP face MOAT_CROSS,
MOAT_PARITY, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3, and WIND_BRIDGE are
promoted. The common lemmas `mg_value`, `mg_pos`, `mg_floor_zero`, and
`mg_reference_one` hold independently of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNeutronStar

namespace Uroboraeus.Physics.Magnetar

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.Planck
  Uroboraeus.Physics.HiggsPotential Uroboraeus.Physics.LatticeHVP
  Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic mass scale of the magnetar, normalised to one. -/
def magnetarScale : ℚ := 1

theorem mg_value : magnetarScale = 1 := rfl

theorem mg_pos : 0 < magnetarScale := by norm_num [magnetarScale]

theorem mg_floor_zero : (0 : ℚ) < magnetarScale := mg_pos

theorem mg_reference_one : referenceMassSq 1 = (magnetarScale : ℝ) := by
  simp [referenceMassSq, magnetarScale]

/-- ZWIND expressed for the magnetar: a nonzero integer winding carries
a nonzero loop scale at that winding depth, equal to the corresponding
power of the Schwinger term. -/
theorem mg_zwind :
    ∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0
      ∧ loopScale n.natAbs = schwingerTerm ^ n.natAbs :=
  ⟨1, one_ne_zero, ne_of_gt (loopScale_pos 1), by simp [loopScale]⟩

/-- MOAT_CROSS expressed for the magnetar: every point of the dispersive
interval lies below the moat witness and every point of the lattice
interval lies above it. -/
theorem mg_moat_cross :
    (∀ x ∈ dispersiveInterval, x < moatWitness) ∧
    (∀ y ∈ latticeInterval, moatWitness < y) :=
  hp_moat_cross

/-- MOAT_PARITY expressed for the magnetar: the reference coordinate one
carries odd parity, its mass is not its own negation, and it differs
from the generation zero mass. -/
theorem mg_moat_parity :
    (1 : ℤ) % 2 ≠ 0 % 2 ∧ ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
    referenceMassSq 1 ≠ referenceMassSq 0 :=
  ⟨by norm_num, by simp [referenceMassSq]; norm_num,
    by simp [referenceMassSq]⟩

/-- BRIDGE_COMM expressed for the magnetar: the canonical position and
momentum operators of the bridge do not commute. -/
theorem mg_bridge_comm :
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) :=
  pk_bridge_commutator

/-- BRIDGE_EXIST expressed for the magnetar: a nonzero bridge point
exists at reference coordinate one. -/
theorem mg_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 expressed for the magnetar: three copies of the generation
lepton mass exhaust the three lepton kinds. -/
theorem mg_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- WIND_BRIDGE expressed for the magnetar: the integer winding crosses
through a nonzero bridge point at reference coordinate one. -/
theorem mg_wind_bridge :
    (∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0)
      ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) :=
  ⟨⟨1, one_ne_zero, ne_of_gt (loopScale_pos 1)⟩, electron_bridge_exist⟩

/-- Uroboræus reconstruction for the magnetar: the scale is one and
positive, the FP promoted atom ZWIND holds, the floor bound holds, the
EP promoted atoms MOAT_CROSS, MOAT_PARITY, BRIDGE_COMM, BRIDGE_EXIST,
STITCH_3, and WIND_BRIDGE hold, and the reference mass is realised at
generation one. Eleven conjuncts. -/
theorem magnetar_summary :
    magnetarScale = 1 ∧ 0 < magnetarScale ∧
    (∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0
      ∧ loopScale n.natAbs = schwingerTerm ^ n.natAbs) ∧
    (0 : ℚ) < magnetarScale ∧
    ((∀ x ∈ dispersiveInterval, x < moatWitness) ∧
      (∀ y ∈ latticeInterval, moatWitness < y)) ∧
    ((1 : ℤ) % 2 ≠ 0 % 2 ∧ ¬(referenceMassSq 1 = -referenceMassSq 1) ∧
      referenceMassSq 1 ≠ referenceMassSq 0) ∧
    ¬(Uroboraeus.Physics.MuonDecay.positionOperator *
        Uroboraeus.Physics.MuonDecay.momentumOperator -
      Uroboraeus.Physics.MuonDecay.momentumOperator *
        Uroboraeus.Physics.MuonDecay.positionOperator = 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    ((∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0)
      ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)) ∧
    referenceMassSq 1 = (magnetarScale : ℝ) :=
  ⟨mg_value, mg_pos, mg_zwind, mg_floor_zero, mg_moat_cross,
    mg_moat_parity, mg_bridge_comm, mg_bridge_exist, mg_stitch_3,
    mg_wind_bridge, mg_reference_one⟩

#print axioms magnetar_summary

end Uroboraeus.Physics.Magnetar

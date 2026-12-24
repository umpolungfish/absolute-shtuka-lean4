import Imscribing.UroboraeusFyzziksDecomp.UroboraeusOneWaySpeedMeasurement

/-!
# Pre-Transition State

Decomposition of catalog entry `pre_transition_state` into the Uroboraeus /
Physics / Standard Model framework.

Tuple: wedge dimensionality (⊢), box product topology (⊣), supervenience (≻),
asymmetric parity (≺), classical fidelity (⋈), moderate kinetics (⊤), local
scope (∈), conjunctive composition (∋), critical self-modeling (⊙), one-step
chirality (⊥), many identical stoichiometry (⊞), and trivial winding (⊡):

`⟨𐑛𐑶𐑩𐑗𐑱𐑤𐑚𐑝⊙𐑒𐑕𐑷⟩`

Ouroboricity tier O1 on both faces, distance 1.7939 from CL8NK and 1.4759
from CL9NK.

Finding: the FP promotes a critical self-modeling point. The EP promotes a
prime point and a three-generation stitch, and retains the critical point.
The common lemmas fix the value, its positivity, the vanishing at the floor,
and the reference value one.
-/

namespace Uroboraeus.Physics.PreTransitionState

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

def preTransitionScale : ℚ := 1

theorem pts_value : preTransitionScale = 1 := rfl

theorem pts_pos : (0 : ℚ) < preTransitionScale := by norm_num [preTransitionScale]

theorem pts_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem pts_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

theorem pts_phi_c : Real.sqrt ((preTransitionScale : ℝ) ^ 2) = (preTransitionScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [preTransitionScale]

theorem pts_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
    referenceMassSq 0 ≠ referenceMassSq 1 ∧
    referenceMassSq 1 ≠ referenceMassSq 2 ∧
    referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

theorem pts_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

theorem pre_transition_state_summary :
    preTransitionScale = 1 ∧
    (0 : ℚ) < preTransitionScale ∧
    Real.sqrt ((preTransitionScale : ℝ) ^ 2) = (preTransitionScale : ℝ) ∧
    referenceMassSq 0 = 0 ∧
    (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0) ∧
    (3 * generationLeptons = Fintype.card LeptonKind) ∧
    referenceMassSq 1 = 1 :=
  ⟨pts_value, pts_pos, pts_phi_c, pts_floor_zero, pts_prime_point,
    pts_stitch_3, pts_reference_one⟩

#print axioms pre_transition_state_summary

end Uroboraeus.Physics.PreTransitionState

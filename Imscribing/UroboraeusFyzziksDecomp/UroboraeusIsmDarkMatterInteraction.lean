import Imscribing.UroboraeusFyzziksDecomp.UroboraeusComptonWavelength

/-!
# ISM dark matter interaction

Decomposition of the catalog entry `ism_dark_matter_interaction`, the
interaction of dark matter with the interstellar medium, through which
halo particles scatter from the gas and dust of the Galaxy without
producing any direct laboratory signal.

Tuple `⟨𐑼𐑡𐑽𐑗𐑱𐑪𐑔𐑝𐑢𐑓𐑳𐑷⟩`: triangle dimensionality, network topology,
adjoint coupling, asymmetric parity, classical fidelity, moderate kinetics,
mesoscale scope, conjunctive composition, subcritical self-modeling,
memoryless chirality, many heterogeneous stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.9739 from
CL8NK and 1.6563 from CL9NK.

## Finding

On the CL8NK face no atom is promoted; on the CL9NK face the promoted atoms
are `INFINITE_EXT`, `BRIDGE_EXIST`, `STITCH_3` and `MOAT_BRIDGE_TYPE`. The
nonvanishing of every loop scale, a nonzero bridge mass value at reference
coordinate one, the threefold generation stitch, and the moat bridge type
separating the dispersive interval from the lattice interval are realized
here on the exceptional face alone, together with the common scale lemmas
`idm_value`, `idm_pos`, `idm_floor_zero` and `idm_reference_one`.
-/

namespace Uroboraeus.Physics.IsmDarkMatterInteraction

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic interaction scale in normalized units. -/
def ismScale : ℚ := 1

theorem idm_value : ismScale = 1 := rfl

theorem idm_pos : (0 : ℚ) < ismScale := by norm_num [ismScale]

theorem idm_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem idm_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- INFINITE_EXT (exceptional face): every loop scale is nonzero. -/
theorem idm_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge mass value
exists at reference coordinate one. -/
theorem idm_bridge_exist : ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- STITCH_3 (exceptional face): three generations counted against
the lepton kind cardinality. -/
theorem idm_stitch_3 : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (exceptional face): a bridge point separates
the dispersive interval from the lattice interval. -/
theorem idm_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Summary of the ISM dark matter interaction decomposition. -/
theorem ism_dark_matter_interaction_summary :
    ismScale = 1 ∧ (0 : ℚ) < ismScale ∧
    referenceMassSq 0 = 0 ∧
    (∀ n : ℕ, loopScale n ≠ 0) ∧
    (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨idm_value, idm_pos, idm_floor_zero, idm_infinite_ext, idm_bridge_exist,
    idm_stitch_3, idm_moat_bridge_type, idm_reference_one⟩

#print axioms ism_dark_matter_interaction_summary

end Uroboraeus.Physics.IsmDarkMatterInteraction

/-
# Topological Carbon Allotrope

Native Lean incarnation of the CLINK decomposition of catalog entry
`topological_carbon_allotrope`, obtained with
`clink_decompose(entry="topological_carbon_allotrope", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑨𐑡𐑩𐑗𐑱𐑪𐑚𐑝𐑢𐑓𐑕𐑷⟩
triangle dimensionality, network topology, supervenience coupling,
asymmetric parity, classical fidelity, moderate kinetics, local scope,
conjunctive composition, subcritical self-modeling, memoryless chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 2.0598 from CL8NK (FP), distance 1.6722 from CL9NK (EP).

Finding: on the FP face no atom is promoted. On the EP face
INFINITE_EXT and STITCH_3 are promoted. The common lemmas `tca_value`,
`tca_pos`, `tca_floor_zero`, and `tca_reference_one` hold independently
of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusHeliumSuperfluid

namespace Uroboraeus.Physics.TopologicalCarbonAllotrope

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of the topological carbon allotrope,
normalised to one. -/
def allotropeScale : ℚ := 1

theorem tca_value : allotropeScale = 1 := rfl

theorem tca_pos : 0 < allotropeScale := by norm_num [allotropeScale]

theorem tca_floor_zero : (0 : ℚ) < allotropeScale := tca_pos

theorem tca_reference_one : referenceMassSq 1 = (allotropeScale : ℝ) := by
  simp [referenceMassSq, allotropeScale]

/-- INFINITE_EXT expressed for the topological carbon allotrope: every
generation loop value is nonvanishing. -/
theorem tca_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- STITCH_3 expressed for the topological carbon allotrope: three
copies of the generation lepton mass exhaust the three lepton kinds. -/
theorem tca_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for the topological carbon allotrope: the
scale is one and positive, the floor bound holds, the EP promoted atoms
INFINITE_EXT and STITCH_3 hold, and the reference mass is realised at
generation one. Six conjuncts. -/
theorem topological_carbon_allotrope_summary :
    allotropeScale = 1 ∧ 0 < allotropeScale ∧ (0 : ℚ) < allotropeScale ∧
    (∀ n : ℕ, loopScale n ≠ 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (allotropeScale : ℝ) :=
  ⟨tca_value, tca_pos, tca_floor_zero, tca_infinite_ext, tca_stitch_3,
    tca_reference_one⟩

#print axioms topological_carbon_allotrope_summary

end Uroboraeus.Physics.TopologicalCarbonAllotrope

/-
# Carbon Ferromagnetism

Native Lean incarnation of the CLINK decomposition of catalog entry
`carbon_ferromagnetism`, obtained with
`clink_decompose(entry="carbon_ferromagnetism", navigator="both",
discipline="category_theory", validate=true, output="json")`.

Tuple: ⟨𐑨𐑡𐑩𐑗𐑱𐑪𐑚𐑝𐑢𐑓𐑕𐑷⟩
triangle dimensionality, network topology, supervenience coupling,
asymmetric parity, classical fidelity, moderate kinetics, local scope,
conjunctive composition, subcritical self-modeling, memoryless chirality,
many identical stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O₀ on both faces,
distance 2.0598 from CL8NK (FP), distance 1.6722 from CL9NK (EP).

Finding: on the FP face no atom is promoted. On the EP face
INFINITE_EXT and STITCH_3 are promoted. The common lemmas `cfm_value`,
`cfm_pos`, `cfm_floor_zero`, and `cfm_reference_one` hold independently
of either face.
-/
import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNeutralAtomQubits

namespace Uroboraeus.Physics.CarbonFerromagnetism

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential

/-- The characteristic mass scale of carbon ferromagnetism,
normalised to one. -/
def carbonScale : ℚ := 1

theorem cfm_value : carbonScale = 1 := rfl

theorem cfm_pos : 0 < carbonScale := by norm_num [carbonScale]

theorem cfm_floor_zero : (0 : ℚ) < carbonScale := cfm_pos

theorem cfm_reference_one : referenceMassSq 1 = (carbonScale : ℝ) := by
  simp [referenceMassSq, carbonScale]

/-- INFINITE_EXT expressed for carbon ferromagnetism: every generation
loop value is nonvanishing. -/
theorem cfm_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- STITCH_3 expressed for carbon ferromagnetism: three copies of the
generation lepton mass exhaust the three lepton kinds. -/
theorem cfm_stitch_3 :
    3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- Uroboræus reconstruction for carbon ferromagnetism: the scale is one
and positive, the floor bound holds, the EP promoted atoms
INFINITE_EXT and STITCH_3 hold, and the reference mass is realised at
generation one. Six conjuncts. -/
theorem carbon_ferromagnetism_summary :
    carbonScale = 1 ∧ 0 < carbonScale ∧ (0 : ℚ) < carbonScale ∧
    (∀ n : ℕ, loopScale n ≠ 0) ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    referenceMassSq 1 = (carbonScale : ℝ) :=
  ⟨cfm_value, cfm_pos, cfm_floor_zero, cfm_infinite_ext, cfm_stitch_3,
    cfm_reference_one⟩

#print axioms carbon_ferromagnetism_summary

end Uroboraeus.Physics.CarbonFerromagnetism

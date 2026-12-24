import Imscribing.UroboraeusFyzziksDecomp.UroboraeusS241125n

/-!
# UroboraeusFyzziksDecomp: silicon ion beam

Decomposition of the catalog entry `silicon_ion_beam`
(the ionized silicon isotope beam, trajectories diverging
slightly from the mass difference and bent by a perpendicular
magnetic field).

The tuple ⟨𐑼𐑡𐑩𐑗𐑱𐑘𐑔𐑠𐑢𐑒𐑕𐑷⟩ carries triangle dimensionality,
network topology, supervenience coupling, asymmetric parity,
classical fidelity, frozen-disorder kinetics, mesoscale scope,
sequential composition, subcritical criticality, one-step
chirality, many-identical stoichiometry, and trivial winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O0 on both faces, FP distance 1.663, EP distance 1.8392.

Finding: the fixed-point face promotes the sequential axis
alone. The beam descent factors through two loop steps. The
exceptional face keeps the sequence and adds the bridge
existence: a nonzero bridge point exists at reference
coordinate one. The classical fidelity withholds the bridge
commutator, the subcritical criticality withholds the critical
gate on both faces, and the one-step chirality withholds every
tower and the infinite stitch.
-/

namespace Uroboraeus.Physics.SiliconIonBeam

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron

/-- The silicon ion beam scale in normalized units: unity, the
beam seed at reference coordinate one. -/
def siliconIonBeamScale : ℚ := 1

theorem sib_value : siliconIonBeamScale = 1 := rfl

theorem sib_pos : (0 : ℚ) < siliconIonBeamScale := by
  norm_num [siliconIonBeamScale]

theorem sib_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem sib_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- SEQAX: the beam descent factors through two steps of the
loop scale. -/
theorem sib_seqax :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem sib_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

theorem silicon_ion_beam_summary : siliconIonBeamScale = 1
    ∧ (0 : ℚ) < siliconIonBeamScale
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ referenceMassSq 0 = 0
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ referenceMassSq 1 = 1 :=
  ⟨sib_value, sib_pos, sib_seqax, sib_floor_zero, sib_bridge_exist,
    sib_reference_one⟩

#print axioms silicon_ion_beam_summary

end Uroboraeus.Physics.SiliconIonBeam

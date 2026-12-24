import Imscribing.UroboraeusFyzziksDecomp.UroboraeusSkyrmion

/-!
# UroboraeusFyzziksDecomp: OMG particle

Decomposition of the catalog entry `omg_particle`
(the ultra-high-energy cosmic ray detected by Fly's Eye on
15 Oct 1991 at Dugway, at roughly 320 EeV, above the GZK
cutoff, the highest-energy cosmic ray ever observed).

The tuple ⟨𐑛𐑡𐑑𐑯𐑱𐑺𐑔𐑠⊙𐑓𐑙𐑭⟩ carries point
dimensionality, network topology, categorical coupling,
full-symmetry parity, classical fidelity, fast kinetics,
mesoscale scope, sequential composition, critical
criticality, memoryless chirality, one-to-one stoichiometry,
and integer winding.
SIC-POVM readout (clink_decompose, both faces, category_theory):
tier O2 on both faces, FP distance 2.2399, EP distance 1.697.

Finding: the fixed-point face promotes the sequential axis, the
critical gate, and the integer winding: the two-step loop
advances as the initial scale times the squared Schwinger term,
the critical gate squared returns the scale itself, and a
nonzero integer winding carries a nonzero loop scale. The
exceptional face keeps the sequential axis and critical gate
and adds the prime point, bridge composition, bridge existence,
and the winding bridge: the reference mass point is
nondegenerate, two loop steps compose across the gap, a nonzero
bridge point exists at reference coordinate one, and the winding
crosses through that bridge.
-/

namespace Uroboraeus.Physics.OmgParticle

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron

/-- The OMG particle scale in normalized units: unity, the
highest-energy arrival at reference coordinate one. -/
def omgParticleScale : ℚ := 1

theorem omg_value : omgParticleScale = 1 := rfl

theorem omg_pos : (0 : ℚ) < omgParticleScale := by
  norm_num [omgParticleScale]

theorem omg_floor_zero : referenceMassSq 0 = 0 := by
  simp [referenceMassSq]

theorem omg_reference_one : referenceMassSq 1 = 1 := by
  simp [referenceMassSq]

/-- SEQAX (both faces): the two-step loop advance is the
initial loop scale times the squared Schwinger term. -/
theorem omg_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- PHI_C (both faces): the critical gate squared returns the
scale itself under the square root. -/
theorem omg_phi_c :
    Real.sqrt ((omgParticleScale : ℝ) ^ 2) = (omgParticleScale : ℝ) := by
  apply Real.sqrt_sq
  norm_num [omgParticleScale]

/-- ZWIND (fixed-point face): a nonzero integer winding carries
a nonzero loop scale at that winding depth. -/
theorem omg_zwind :
    ∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0
      ∧ loopScale n.natAbs = schwingerTerm ^ n.natAbs :=
  ⟨1, one_ne_zero, ne_of_gt (loopScale_pos 1), by simp [loopScale]⟩

/-- PRIME_POINT (exceptional face): the reference mass point is
nondegenerate. -/
theorem omg_prime_point :
    Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0 :=
  electron_prime_point

/-- BRIDGE_COMP (exceptional face): the two-step loop composition
across the generation gap. -/
theorem omg_bridge_comp :
    loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- BRIDGE_EXIST (exceptional face): a nonzero bridge point
exists at reference coordinate one. -/
theorem omg_bridge_exist :
    ∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1 :=
  electron_bridge_exist

/-- WIND_BRIDGE (exceptional face): the integer winding crosses
through a nonzero bridge point. -/
theorem omg_wind_bridge :
    (∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0)
      ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1) :=
  ⟨⟨1, one_ne_zero, ne_of_gt (loopScale_pos 1)⟩, electron_bridge_exist⟩

theorem omg_particle_summary : omgParticleScale = 1
    ∧ (0 : ℚ) < omgParticleScale
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ Real.sqrt ((omgParticleScale : ℝ) ^ 2) = (omgParticleScale : ℝ)
    ∧ (∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0
      ∧ loopScale n.natAbs = schwingerTerm ^ n.natAbs)
    ∧ referenceMassSq 0 = 0
    ∧ (Flavor.massVandermonde referenceMassSq ≠ 0 ∧
      referenceMassSq 0 ≠ referenceMassSq 1 ∧
      referenceMassSq 1 ≠ referenceMassSq 2 ∧
      referenceMassSq 2 ≠ referenceMassSq 0)
    ∧ loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2
    ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1)
    ∧ ((∃ n : ℤ, n ≠ 0 ∧ loopScale n.natAbs ≠ 0)
      ∧ (∃ m : ℝ, m ≠ 0 ∧ m = referenceMassSq 1))
    ∧ referenceMassSq 1 = 1 :=
  ⟨omg_value, omg_pos, omg_seqax, omg_phi_c, omg_zwind, omg_floor_zero,
    omg_prime_point, omg_bridge_comp, omg_bridge_exist, omg_wind_bridge,
    omg_reference_one⟩

#print axioms omg_particle_summary

end Uroboraeus.Physics.OmgParticle

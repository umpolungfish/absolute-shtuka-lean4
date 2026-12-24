import Imscribing.UroboraeusFyzziksDecomp.UroboraeusStringTheory

/-!
# Reeves mass from frequency

Decomposition of the catalog entry `reeves_mass_from_frequency`, the proposal
that rest mass arises from an intrinsic characteristic frequency of the
particle, in the spirit of the Compton relation between mass and frequency.

Tuple `⟨𐑨𐑡𐑩𐑗𐑱𐑺𐑲𐑝𐑢𐑓𐑳𐑷⟩`: triangle dimensionality, network topology,
supervenience coupling, asymmetric parity, classical fidelity, fast
kinetics, maximal scope, conjunctive composition, subcritical
self-modeling, memoryless chirality, many heterogeneous stoichiometry,
trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 2.0344 from
CL8NK and 1.6228 from CL9NK.

## Finding

On the CL8NK face no atom is promoted; on the CL9NK face the promoted atoms
are `STITCH_3` and `MOAT_BRIDGE_TYPE`. The threefold generation stitch,
counting three leptons per generation against the lepton kind count, and
the moat bridge type separating the dispersive interval from the lattice
interval are realized here on the exceptional face alone, together with
the common scale lemmas `rmf_value`, `rmf_pos`, `rmf_floor_zero` and
`rmf_reference_one`.
-/

namespace Uroboraeus.Physics.ReevesMassFromFrequency

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron Uroboraeus.Physics.HiggsPotential
  Uroboraeus.Physics.LatticeHVP Uroboraeus.Physics.MuonG2Anomaly

/-- The characteristic frequency scale in normalized units. -/
def rmfScale : ℚ := 1

theorem rmf_value : rmfScale = 1 := rfl

theorem rmf_pos : (0 : ℚ) < rmfScale := by norm_num [rmfScale]

theorem rmf_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem rmf_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- STITCH_3 (exceptional face): three generations counted against
the lepton kind cardinality. -/
theorem rmf_stitch_3 : 3 * generationLeptons = Fintype.card LeptonKind :=
  stitch_three_generations

/-- MOAT_BRIDGE_TYPE (exceptional face): a bridge point separates
the dispersive interval from the lattice interval. -/
theorem rmf_moat_bridge_type :
    ∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y) :=
  ⟨moatWitness, moat_cross_witness⟩

/-- Summary of the Reeves mass from frequency decomposition. -/
theorem reeves_mass_from_frequency_summary :
    rmfScale = 1 ∧ (0 : ℚ) < rmfScale ∧
    referenceMassSq 0 = 0 ∧
    3 * generationLeptons = Fintype.card LeptonKind ∧
    (∃ w : ℝ, (∀ x ∈ dispersiveInterval, x < w) ∧ (∀ y ∈ latticeInterval, w < y)) ∧
    referenceMassSq 1 = 1 :=
  ⟨rmf_value, rmf_pos, rmf_floor_zero, rmf_stitch_3, rmf_moat_bridge_type,
    rmf_reference_one⟩

#print axioms reeves_mass_from_frequency_summary

end Uroboraeus.Physics.ReevesMassFromFrequency

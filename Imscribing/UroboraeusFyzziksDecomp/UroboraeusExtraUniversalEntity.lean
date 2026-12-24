import Imscribing.UroboraeusFyzziksDecomp.UroboraeusExtraDimensionalEntity

/-!
# Extrauniversal Entity

Decomposition of the catalog entry `extrauniversal_entity`, an entity
situated outside the reference universe of the Standard Model spectrum.

Tuple `⟨𐑼𐑶𐑩𐑗𐑱𐑪𐑚𐑠𐑢𐑓𐑙𐑷⟩`: triangle dimensionality,
box product topology, supervenience coupling, asymmetric parity,
classical fidelity, moderate kinetics, local scope, sequential
composition, subcritical self-modeling, memoryless chirality, one to one
stoichiometry, trivial winding.

SIC-POVM readout: ouroboricity tier O0 on both faces, distance 1.6711
from CL8NK and 1.9514 from CL9NK.

## Finding

On the CL8NK face the promoted atom is `SEQAX`; on the CL9NK face the
promoted atoms are `INFINITE_EXT` and `SEQAX`. The two-step sequential
axiom occurs on both faces, and the exceptional face adds the unbounded
extension of the loop scale. Together with the common scale lemmas
`eu_value`, `eu_pos`, `eu_floor_zero` and `eu_reference_one`.
-/

namespace Uroboraeus.Physics.ExtraUniversalEntity

open Uroboraeus.Physics.StandardModel Uroboraeus.Physics.Lepton
  Uroboraeus.Physics.NeutrinoOscillation Uroboraeus.Physics.MuonG2
  Uroboraeus.Physics.Electron

/-- The characteristic extrauniversal scale in normalized units. -/
def extraUniversalScale : ℚ := 1

theorem eu_value : extraUniversalScale = 1 := rfl

theorem eu_pos : (0 : ℚ) < extraUniversalScale := by
  norm_num [extraUniversalScale]

theorem eu_floor_zero : referenceMassSq 0 = 0 := by simp [referenceMassSq]

theorem eu_reference_one : referenceMassSq 1 = 1 := by simp [referenceMassSq]

/-- SEQAX (both faces): the two-step loop law holds. -/
theorem eu_seqax : loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2 :=
  seqax_two_step

/-- INFINITE_EXT (exceptional face): the loop scale never vanishes. -/
theorem eu_infinite_ext : ∀ n : ℕ, loopScale n ≠ 0 :=
  fun n => ne_of_gt (loopScale_pos n)

/-- Summary of the extrauniversal entity decomposition. -/
theorem extrauniversal_entity_summary :
    extraUniversalScale = 1 ∧ (0 : ℚ) < extraUniversalScale ∧
    (loopScale (0 + 2) = loopScale 0 * schwingerTerm ^ 2) ∧
    referenceMassSq 0 = 0 ∧
    (∀ n : ℕ, loopScale n ≠ 0) ∧
    referenceMassSq 1 = 1 :=
  ⟨eu_value, eu_pos, eu_seqax, eu_floor_zero, eu_infinite_ext,
    eu_reference_one⟩

#print axioms eu_value
#print axioms eu_pos
#print axioms eu_floor_zero
#print axioms eu_reference_one
#print axioms eu_seqax
#print axioms eu_infinite_ext
#print axioms extrauniversal_entity_summary

end Uroboraeus.Physics.ExtraUniversalEntity

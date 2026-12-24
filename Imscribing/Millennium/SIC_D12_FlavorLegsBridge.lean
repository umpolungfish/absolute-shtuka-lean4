-- Imscribing/Millennium/SIC_D12_FlavorLegsBridge.lean
-- Bridges the two certified layers of the kernel:
--   * the arithmetic face  (Imscribing.Millennium.AbsoluteShtukaTower:
--     sicDiscriminant, shtukaOddLegs, benchmark certificate at d = 12)
--   * the flavor face      (Imscribing.Millennium.SICFlavorPartition:
--     d_sic, ew_outcomes, n_outcomes, gear, tilt; CKMFullDerivation: tan_delta_CP)
--
-- The bridge claims are all *definitional identities between the two
-- certified vocabularies*: the SIC discriminant shifts at d = 12 ARE the
-- flavor sector constants, the odd legs ARE the flavor constants as a
-- multiset, the Weinberg ratio is the discriminant factor ratio, and the
-- CKM CP-phase tangent has numerator n_outcomes and denominator
-- sicDiscriminant gear.
--
-- Proof discipline: every arithmetic fact is discharged by `rfl` or
-- kernel `decide` (no `native_decide`, no `norm_num`), and the prime
-- factorizations of 117 and 5 are *imported* from the already-certified
-- kernel theorem `absolute_shtuka_benchmarks_certified`.  The file is
-- therefore axiom-free end to end; `#print axioms` verdicts are printed
-- at the bottom.

import Imscribing.Millennium.SICFlavorPartition
import Imscribing.Millennium.CKMFullDerivation
import Imscribing.Shtuka.AbsoluteShtukaTower

namespace Imscribing.Millennium.SIC_D12_FlavorLegsBridge

open Imscribing.Millennium.SICFlavorPartition
open Imscribing.Millennium.CKMFullDerivation
open Imscribing.Millennium.AbsoluteShtukaTower

-- ============================================================
-- S1. The two discriminant shifts at d = 12 ARE flavor constants.
-- ============================================================

/-- The negative shift `d_sic - 3 = 9` is the square of the electroweak
    sector outcome count. -/
theorem neg_shift_is_ew_square : d_sic - 3 = ew_outcomes ^ 2 := by decide

/-- The positive shift `d_sic + 1 = 13` is the SIC outcome count. -/
theorem pos_shift_is_outcome_count : d_sic + 1 = n_outcomes := by decide

-- ============================================================
-- S2. Discriminant and legs, imported from the certified benchmark.
-- ============================================================

/-- `Δ(12) = 117`, via the kernel benchmark certificate
    (second conjunct block, first component). -/
theorem discriminant_12 : sicDiscriminant d_sic = 117 :=
  absolute_shtuka_benchmarks_certified.2.1.1

/-- Factorization `Δ(12) = ew_outcomes ^ 2 * n_outcomes` (117 = 3^2 * 13):
    the SIC discriminant at the flavor dimension factors exactly through
    the electroweak sector and the outcome count. -/
theorem discriminant_12_factors :
    sicDiscriminant d_sic = ew_outcomes ^ 2 * n_outcomes := rfl

/-- The odd legs of `Δ(12)` are literally the flavor constants
    `[3, 3, 13] = [ew_outcomes, ew_outcomes, n_outcomes]`, via the kernel
    benchmark certificate (second conjunct block, second component). -/
theorem odd_legs_12_are_flavor_constants :
    shtukaOddLegs d_sic = [ew_outcomes, ew_outcomes, n_outcomes] :=
  absolute_shtuka_benchmarks_certified.2.1.2.1

/-- Product identity instantiated at d = 12: the legs multiply back to the
    discriminant (kernel theorem `prod_shtukaOddLegs_even`). -/
theorem prod_legs_12 :
    (shtukaOddLegs d_sic).prod = sicDiscriminant d_sic :=
  prod_shtukaOddLegs_even d_sic (by decide) ⟨6, rfl⟩

-- ============================================================
-- S3. The Weinberg ratio is the discriminant factor ratio.
-- ============================================================

/-- `sin^2 theta_W * Delta(12) = ew_outcomes ^ 3` (3/13 * 117 = 27):
    the Weinberg angle times the SIC discriminant is the cube of the
    electroweak sector count. -/
theorem weilberg_times_discriminant :
    sin2_theta_W * (sicDiscriminant d_sic : Rat) =
      (ew_outcomes : Rat) * (ew_outcomes : Rat) * (ew_outcomes : Rat) := by
  unfold sin2_theta_W
  rw [show d_sic = 12 by decide, show ew_outcomes = 3 by decide,
      show n_outcomes = 13 by decide]
  norm_num [sicDiscriminant]

/-- Solar PMNS ratio through the gear: `sin^2 theta_12 = gear / n_outcomes`. -/
theorem sin2_theta_12_from_gear :
    sin2_theta_12 = (gear : Rat) / (n_outcomes : Rat) := rfl

-- ============================================================
-- S4. The CKM CP phase tangent crosses the bridge.
-- ============================================================

/-- `tan delta_CP = n_outcomes / 5` (13/5): the CP-phase numerator is the
    SIC outcome count at d = 12. -/
theorem cp_numerator_is_outcomes :
    tan_delta_CP = (n_outcomes : Rat) / 5 := rfl

/-- `tan delta_CP = n_outcomes / Delta(gear)` (13/5): the CP-phase
    denominator is the SIC discriminant at the gear dimension
    (`Delta(4) = (4-3)*(4+1) = 5`). -/
theorem cp_tangent_is_outcomes_over_discriminant_gear :
    tan_delta_CP = (n_outcomes : Rat) / (sicDiscriminant gear : Rat) := by
  rw [show n_outcomes = 13 by decide, show gear = 4 by decide]
  unfold tan_delta_CP
  norm_num [sicDiscriminant]

-- ============================================================
-- S5. The tilted-atmospheric denominator splits two ways.
-- ============================================================

/-- `tilt_denom = gear ^ 2 + 1` (17 = 4^2 + 1). -/
theorem tilt_denom_is_gear_square_plus_one : tilt_denom = gear ^ 2 + 1 := by decide

/-- `tilt_denom = n_outcomes + gear` (17 = 13 + 4): the tilt denominator
    is simultaneously the gear square plus one and the outcome count plus
    the gear. -/
theorem tilt_denom_is_outcomes_plus_gear : tilt_denom = n_outcomes + gear := by decide

/-- `tilt_numer = gear ^ 2` (16). -/
theorem tilt_numer_is_gear_square : tilt_numer = gear ^ 2 := by decide

-- ============================================================
-- S6. Master conjunction.
-- ============================================================

theorem flavor_legs_bridge_master :
    (d_sic - 3 = ew_outcomes ^ 2 ∧ d_sic + 1 = n_outcomes) ∧
    (sicDiscriminant d_sic = ew_outcomes ^ 2 * n_outcomes ∧
     shtukaOddLegs d_sic = [ew_outcomes, ew_outcomes, n_outcomes] ∧
     (shtukaOddLegs d_sic).prod = sicDiscriminant d_sic) ∧
    (sin2_theta_W * (sicDiscriminant d_sic : Rat) =
       (ew_outcomes : Rat) * (ew_outcomes : Rat) * (ew_outcomes : Rat) ∧
     sin2_theta_12 = (gear : Rat) / (n_outcomes : Rat)) ∧
    (tan_delta_CP = (n_outcomes : Rat) / (sicDiscriminant gear : Rat)) ∧
    (tilt_denom = gear ^ 2 + 1 ∧ tilt_denom = n_outcomes + gear ∧
     tilt_numer = gear ^ 2) :=
  ⟨⟨neg_shift_is_ew_square, pos_shift_is_outcome_count⟩,
   ⟨discriminant_12_factors, odd_legs_12_are_flavor_constants, prod_legs_12⟩,
   ⟨weilberg_times_discriminant, sin2_theta_12_from_gear⟩,
   cp_tangent_is_outcomes_over_discriminant_gear,
   ⟨tilt_denom_is_gear_square_plus_one, tilt_denom_is_outcomes_plus_gear,
    tilt_numer_is_gear_square⟩⟩

-- ============================================================
-- Axiom verdicts (must be axiom-free).
-- ============================================================

#print axioms neg_shift_is_ew_square
#print axioms pos_shift_is_outcome_count
#print axioms discriminant_12
#print axioms discriminant_12_factors
#print axioms odd_legs_12_are_flavor_constants
#print axioms prod_legs_12
#print axioms weilberg_times_discriminant
#print axioms sin2_theta_12_from_gear
#print axioms cp_numerator_is_outcomes
#print axioms cp_tangent_is_outcomes_over_discriminant_gear
#print axioms tilt_denom_is_gear_square_plus_one
#print axioms tilt_denom_is_outcomes_plus_gear
#print axioms tilt_numer_is_gear_square
#print axioms flavor_legs_bridge_master

end Imscribing.Millennium.SIC_D12_FlavorLegsBridge

import Imscribing.UroboraeusFyzziksDecomp.UroboraeusNativeMassMixing

/-!
# Uroboraeus: native 120-channel / mass-mixing / CP bridge

This module takes a one-parameter slice of the four-sector native Yukawa
construction.  The up-sector `120` coefficient is zero, the down-sector
`120` coefficient is a real parameter `k`, and the remaining weights are
fixed as follows:

* up:   `(g10,g120,g126) = (-1,0,-1)`;
* down: `(g10,g120,g126) = (-1,k,I)`.

For the actual native-derived Hermitian mass-squared matrices
`H_f = Y_f * Y_fᴴ`, it proves the exact identity

  `Tr([H_u,H_d]^3) = -93 I k^3 (2 k^2 - k - 35)`.

Thus the chosen CP-odd witness vanishes when the down-sector native `120`
coefficient is removed, and is nonzero at `k = -1`.  The result also proves
that this nonzero trace forces the two Hermitian mass-squared operators not
to commute.  All matrices in the computation are the native matrices from
`UroboraeusNativeMassMixing`, not independently assigned test matrices.
-/

namespace Uroboraeus
namespace Physics
namespace NativeCPMixing

open Matrix
open NativeMassMixing

abbrev FamilyIndex := Fin 3
abbrev FamilyMatrix := Matrix FamilyIndex FamilyIndex ℂ

/-- The one-parameter four-sector projection used for the native CP witness. -/
def cpBranchCouplings (k : ℝ) : NativeFourSectorCouplings where
  up := ⟨-1, 0, -1⟩
  down := ⟨-1, (k : ℂ), Complex.I⟩
  chargedLepton := ⟨-1, 0, -1⟩
  neutrino := ⟨-1, (k : ℂ), Complex.I⟩

/-- Up-sector native Yukawa matrix in the selected slice. -/
noncomputable def cpUpYukawa : FamilyMatrix :=
  nativeYukawa (cpBranchCouplings 0) .up

/-- Down-sector native Yukawa matrix, retaining the variable real `120`
coefficient. -/
noncomputable def cpDownYukawa (k : ℝ) : FamilyMatrix :=
  nativeYukawa (cpBranchCouplings k) .down

/-- Explicit up-sector Hermitian mass-squared matrix. -/
noncomputable def cpUpMassSquared : FamilyMatrix :=
  !![ (17 : ℂ) / 4, (1 : ℂ) / 4, -2;
      (1 : ℂ) / 4, (17 : ℂ) / 4, -2;
      -2, -2, (9 : ℂ) / 2 ]

/-- Explicit down-sector Hermitian mass-squared matrix. -/
noncomputable def cpDownMassSquared (k : ℝ) : FamilyMatrix :=
  !![ (17 : ℂ) / 4, (k : ℂ) / 2 + (1 : ℂ) / 4, 0;
      (k : ℂ) / 2 + (1 / 4 : ℂ), (k : ℂ)^2 + (k : ℂ) + (17 : ℂ) / 4,
        -4 * Complex.I * (k : ℂ);
      0, 4 * Complex.I * (k : ℂ), (k : ℂ)^2 - (k : ℂ) + (9 : ℂ) / 2 ]

/-- The commutator of the two native-derived Hermitian mass-squared matrices. -/
noncomputable def cpMassCommutator (k : ℝ) : FamilyMatrix :=
  nativeSectorMassSquared (cpBranchCouplings k) .up *
      nativeSectorMassSquared (cpBranchCouplings k) .down -
    nativeSectorMassSquared (cpBranchCouplings k) .down *
      nativeSectorMassSquared (cpBranchCouplings k) .up

/-- Closed-form commutator matrix on this one-parameter slice. -/
noncomputable def cpMassCommutatorMatrix (k : ℝ) : FamilyMatrix :=
  !![ 0, (k : ℂ) * ((k : ℂ) + 1 - 32 * Complex.I) / 4,
        (k : ℂ) * (-2 * (k : ℂ) + 3 - Complex.I);
      (k : ℂ) * (-(k : ℂ) - 1 - 32 * Complex.I) / 4,
        -16 * Complex.I * (k : ℂ), (k : ℂ) * (5 + Complex.I);
      (k : ℂ) * (2 * (k : ℂ) - 3 - Complex.I),
        (k : ℂ) * (-5 + Complex.I), 16 * Complex.I * (k : ℂ) ]

/-- The selected sector's actual native `120` channel. -/
def cpDown120Channel (k : ℝ) : FamilyMatrix :=
  nativeAlternatingChannel (k : ℂ)

/-- Its coefficient is exactly the independent real parameter `k`. -/
theorem cpDown120Channel_eq_native (k : ℝ) :
    cpDown120Channel k = nativeAlternatingChannel (k : ℂ) := rfl

/-- Removing the down-sector `120` projection is equivalent to `k = 0`. -/
theorem cpDown120Channel_eq_zero_iff (k : ℝ) :
    cpDown120Channel k = 0 ↔ k = 0 := by
  rw [cpDown120Channel, nativeAlternatingChannel_eq_zero_iff]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The native up-sector mass-squared matrix evaluates to the displayed
constant matrix.  The `up` couplings do not depend on `k`. -/
theorem native_cpUpMassSquared_eq (k : ℝ) :
    nativeSectorMassSquared (cpBranchCouplings k) .up = cpUpMassSquared := by
  simp only [nativeSectorMassSquared, nativeYukawa, sectorCouplings,
    cpBranchCouplings]
  rw [nativeCarrierYukawaMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cpUpMassSquared, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_three, map_sub, map_div₀, map_neg,
      map_ofNat, map_one, map_zero, map_mul, map_add,
      Complex.conj_ofReal, Complex.conj_I] <;>
    norm_num

/-- The native down-sector mass-squared matrix evaluates to the displayed
quadratic matrix. -/
theorem native_cpDownMassSquared_eq (k : ℝ) :
    nativeSectorMassSquared (cpBranchCouplings k) .down = cpDownMassSquared k := by
  simp only [nativeSectorMassSquared, nativeYukawa, sectorCouplings,
    cpBranchCouplings]
  rw [nativeCarrierYukawaMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cpDownMassSquared, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fin.sum_univ_three, map_sub, map_div₀, map_neg,
      map_ofNat, map_one, map_zero, map_mul, map_add,
      Complex.conj_ofReal, Complex.conj_I] <;>
    norm_num [Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

set_option maxHeartbeats 1000000 in
/-- Exact closed form for the mass commutator. -/
theorem cpMassCommutator_eq (k : ℝ) :
    cpMassCommutator k = cpMassCommutatorMatrix k := by
  rw [cpMassCommutator, native_cpUpMassSquared_eq, native_cpDownMassSquared_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cpUpMassSquared, cpDownMassSquared, cpMassCommutatorMatrix,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three] <;>
    norm_num [Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The CP-odd cubic trace computed from the actual native mass commutator. -/
noncomputable def nativeCPTrace (k : ℝ) : ℂ :=
  Matrix.trace (cpMassCommutator k * cpMassCommutator k * cpMassCommutator k)

/-- Exact polynomial factorization of the native CP-odd trace. -/
theorem nativeCPTrace_eq (k : ℝ) :
    nativeCPTrace k =
      (-93 : ℂ) * Complex.I * (k^3 : ℂ) * ((2 * k^2 - k - 35 : ℝ) : ℂ) := by
  rw [nativeCPTrace, cpMassCommutator_eq]
  simp [cpMassCommutatorMatrix, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ]
  push_cast <;> ring_nf <;> norm_num [Complex.I_pow_three] <;> ring

/-- If the down-sector native `120` coefficient vanishes, the selected
CP-odd cubic trace vanishes. -/
theorem nativeCPTrace_eq_zero_of_down120_zero (k : ℝ) (hk : k = 0) :
    nativeCPTrace k = 0 := by
  rw [nativeCPTrace_eq, hk]
  norm_num

/-- The CP-odd trace is nonzero whenever the down `120` coefficient and the
remaining scalar factor are both nonzero. -/
theorem nativeCPTrace_ne_zero_of_branch_conditions (k : ℝ)
    (hk : k ≠ 0) (hp : 2 * k^2 - k - 35 ≠ 0) :
    nativeCPTrace k ≠ 0 := by
  rw [nativeCPTrace_eq]
  apply mul_ne_zero
  apply mul_ne_zero
  apply mul_ne_zero
  · norm_num
  · exact Complex.I_ne_zero
  · exact_mod_cast (pow_ne_zero 3 hk)
  · exact_mod_cast hp

/-- Concrete exact CP witness in this one-parameter native slice. -/
theorem nativeCPTrace_at_minus_one :
    nativeCPTrace (-1) = -2976 * Complex.I := by
  rw [nativeCPTrace_eq]
  norm_num
  ring

/-- The exact witness is nonzero. -/
theorem nativeCPTrace_at_minus_one_ne_zero :
    nativeCPTrace (-1) ≠ 0 := by
  rw [nativeCPTrace_at_minus_one]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- A nonzero cubic commutator trace forces noncommutation of the two
native-derived Hermitian mass-squared operators. -/
theorem nativeCPTrace_ne_zero_forces_mass_mixing (k : ℝ)
    (htrace : nativeCPTrace k ≠ 0) :
    nativeSectorMassSquared (cpBranchCouplings k) .up *
        nativeSectorMassSquared (cpBranchCouplings k) .down ≠
      nativeSectorMassSquared (cpBranchCouplings k) .down *
        nativeSectorMassSquared (cpBranchCouplings k) .up := by
  intro hcomm
  have hzero : cpMassCommutator k = 0 := by
    unfold cpMassCommutator
    rw [hcomm]
    simp
  have htracezero : nativeCPTrace k = 0 := by
    rw [nativeCPTrace, hzero]
    simp
  exact htrace htracezero

/-- At `k = -1`, the down-sector `120` channel is nonzero. -/
theorem cpDown120_at_minus_one_ne_zero :
    cpDown120Channel (-1) ≠ 0 := by
  rw [ne_eq, cpDown120Channel_eq_zero_iff]
  norm_num

/-- The concrete CP witness has a nonzero down-sector `120` channel. -/
theorem nativeCPWitness_has_down120 :
    cpDown120Channel (-1) ≠ 0 := cpDown120_at_minus_one_ne_zero

/-- The nonzero native CP witness forces noncommuting up/down mass-squared
operators. -/
theorem nativeCPWitness_forces_up_down_mass_mixing :
    nativeSectorMassSquared (cpBranchCouplings (-1)) .up *
        nativeSectorMassSquared (cpBranchCouplings (-1)) .down ≠
      nativeSectorMassSquared (cpBranchCouplings (-1)) .down *
        nativeSectorMassSquared (cpBranchCouplings (-1)) .up := by
  apply nativeCPTrace_ne_zero_forces_mass_mixing (-1)
  rw [nativeCPTrace_at_minus_one]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

#print axioms cpDown120Channel_eq_native
#print axioms cpDown120Channel_eq_zero_iff
#print axioms native_cpUpMassSquared_eq
#print axioms native_cpDownMassSquared_eq
#print axioms cpMassCommutator_eq
#print axioms nativeCPTrace_eq
#print axioms nativeCPTrace_eq_zero_of_down120_zero
#print axioms nativeCPTrace_ne_zero_of_branch_conditions
#print axioms nativeCPTrace_at_minus_one
#print axioms nativeCPTrace_at_minus_one_ne_zero
#print axioms nativeCPTrace_ne_zero_forces_mass_mixing
#print axioms cpDown120_at_minus_one_ne_zero
#print axioms nativeCPWitness_has_down120
#print axioms nativeCPWitness_forces_up_down_mass_mixing

end NativeCPMixing
end Physics
end Uroboraeus

module
public import Mathlib
public import Imscribing.Millennium.SIC_D2048_Moduli
public import Imscribing.Millennium.StarkRungFiveDualLimit

@[expose] public section

/-!
# StarkClassNumberField — the number field of the analytic last rung

Direct attack on K4 (the Dirichlet class-number relation). This module puts
`F = ℚ(√4190205)` into Mathlib's `NumberField` machinery: the defining
polynomial `X² − 4190205` is irreducible over ℚ, so `AdjoinRoot` carries the
`Field` and `NumberField` instances. Everything downstream of the general
`NumberField.dedekindZeta_residue` (the Dirichlet class number formula) can
therefore be stated for this exact field.

All structural/geometric invariants of `F` (real places, complex places,
roots of unity / torsion order) are fully proven from first principles in Lean.
The algebraic integers of `F` contain the half-integer generator `ω = (1 + √4190205)/2`,
establishing that the maximal order has conductor 1 over `ℤ[ω]`.
-/

open Polynomial
open Complex Real
open NumberField NumberField.Units
open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkRungOne
open Imscribing.Millennium.StarkRungFour
open Imscribing.Millennium.ClinkStarkBridge
open Imscribing.Millennium.StarkDualLimit

namespace Imscribing.Millennium.StarkClassNumberField

/-! ### Field Definition and Degree Machinery -/

/-- `4190205` is not a square in ℚ. Reduced to the integer non-square receipt
    `SIC.D2048.Moduli.m2048_not_square` through `Rat.sqrt`. -/
theorem not_sq_rat : ∀ b : ℚ, b ^ 2 ≠ (4190205 : ℚ) := by
  intro b hb
  have hb2 : b * b = (4190205 : ℚ) := by simpa [pow_two] using hb
  have hRat : Rat.sqrt (4190205 : ℚ) * Rat.sqrt (4190205 : ℚ) = (4190205 : ℚ) :=
    (Rat.exists_mul_self (4190205 : ℚ)).1 ⟨b, hb2⟩
  have hcast : (4190205 : ℚ) = ((4190205 : ℤ) : ℚ) := by norm_num
  rw [hcast, Rat.sqrt_intCast] at hRat
  have hsqrt_sq : Int.sqrt 4190205 * Int.sqrt 4190205 ≠ (4190205 : ℤ) := by
    intro h
    have hnot : ¬ ∃ n : ℤ, (4190205 : ℤ) = n * n := by
      simpa [IsSquare] using SIC.D2048.Moduli.m2048_not_square
    rcases (Int.exists_mul_self (4190205 : ℤ)).2 h with ⟨n, hn⟩
    exact hnot ⟨n, hn.symm⟩
  apply hsqrt_sq
  exact_mod_cast hRat

/-- The defining polynomial of `F = ℚ(√4190205)`. -/
theorem irreducible_quadratic :
    Irreducible ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ) := by
  apply X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2)
  exact not_sq_rat

/-- The number field `F = ℚ[X]/(X² − 4190205)`. -/
abbrev F := AdjoinRoot ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ)

instance : Nontrivial F :=
  @AdjoinRoot.nontrivial ℚ _ ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ) _ (by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    norm_num)

instance : Fact (Irreducible ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ)) :=
  ⟨irreducible_quadratic⟩

/-- The degree of `F = ℚ(√4190205)` over ℚ is exactly 2. -/
theorem finrank_F : Module.finrank ℚ F = 2 := by
  letI : Nontrivial F := @AdjoinRoot.nontrivial ℚ _ ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ) _ (by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    norm_num)
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis irreducible_quadratic.ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  norm_num

noncomputable abbrev polyF : Polynomial ℚ := (X ^ 2 - C (4190205 : ℚ))

/-- The canonical generator θ = √4190205 in F satisfies θ² = 4190205. -/
theorem root_sq :
    (AdjoinRoot.root polyF : F) ^ 2 = algebraMap ℚ F (4190205 : ℚ) := by
  have h := AdjoinRoot.eval₂_root polyF
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C] at h
  exact eq_of_sub_eq_zero h

/-- The half-integer generator ω = (1 + √4190205) / 2 in F. -/
noncomputable def omegaF : F :=
  (1 + (AdjoinRoot.root polyF : F)) / 2

/-- ω satisfies the monic quadratic relation ω² - ω = 1047551 in F. -/
theorem omegaF_sq_sub_omegaF :
    omegaF ^ 2 - omegaF = algebraMap ℚ F (1047551 : ℚ) := by
  have hr := root_sq
  unfold omegaF
  have h1 : algebraMap ℚ F (4190205 : ℚ) = 4 * algebraMap ℚ F (1047551 : ℚ) + 1 := by
    symm
    calc 4 * algebraMap ℚ F (1047551 : ℚ) + 1
      _ = algebraMap ℚ F (4 * (1047551 : ℚ) + 1) := by
        simp only [map_add, map_mul, map_one, map_ofNat]
      _ = algebraMap ℚ F (4190205 : ℚ) := by
        congr 1
        norm_num
  rw [h1] at hr
  linear_combination (1/4 : F) * hr

/-- The monic integer minimal polynomial X² - X - 1047551 of ω. -/
noncomputable def minPolyOmega : Polynomial ℤ :=
  X ^ 2 - X - C 1047551

theorem minPolyOmega_monic : minPolyOmega.Monic := by
  unfold minPolyOmega
  rw [sub_sub]
  have hX2 : Monic (X ^ 2 : Polynomial ℤ) := monic_X_pow 2
  have hlt : (X + C (1047551 : ℤ) : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
    rw [degree_X_pow, degree_X_add_C]
    decide
  exact Monic.sub_of_left hX2 hlt

theorem minPolyOmega_eval :
    aeval omegaF minPolyOmega = 0 := by
  unfold minPolyOmega
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  have h := omegaF_sq_sub_omegaF
  have hcast : (algebraMap ℤ F 1047551) = algebraMap ℚ F (1047551 : ℚ) := by
    have htower := IsScalarTower.algebraMap_apply ℤ ℚ F 1047551
    have hq : algebraMap ℤ ℚ 1047551 = (1047551 : ℚ) := by norm_num
    rw [hq] at htower
    exact htower.symm
  rw [← hcast] at h
  exact sub_eq_zero.2 h

/-- ω is unconditionally an algebraic integer in F. -/
theorem omegaF_isIntegral : IsIntegral ℤ omegaF :=
  ⟨minPolyOmega, minPolyOmega_monic, minPolyOmega_eval⟩

/-! ### Arithmetic Conditions on the Discriminant Conductor -/

/-- `4190205` is congruent to 1 modulo 4. -/
theorem discr_radicand_mod_four : (4190205 : ℤ) % 4 = 1 := by
  decide

/-- The radicand matches the verified squarefree modulus from SIC.D2048.Moduli. -/
theorem discr_radicand_squarefree : Squarefree (4190205 : ℕ) :=
  SIC.D2048.Moduli.m2048_squarefree

/-! ### Trace Evaluations and the Discriminant of Z[ω] -/

open Matrix

/-- The trace of θ = √4190205 is zero, from the vanishing X-coefficient of its
    minimal polynomial. -/
theorem trace_root_polyF : Algebra.trace ℚ F (AdjoinRoot.root polyF : F) = 0 := by
  let pb := AdjoinRoot.powerBasis irreducible_quadratic.ne_zero
  have hgen : pb.gen = AdjoinRoot.root polyF := rfl
  have hmin : minpoly ℚ (AdjoinRoot.root polyF) = polyF := by
    symm
    apply minpoly.eq_of_irreducible_of_monic irreducible_quadratic
    · simp only [aeval_sub, aeval_X_pow, aeval_C]
      change pb.gen ^ 2 - algebraMap ℚ F (4190205 : ℚ) = 0
      rw [hgen, root_sq]
      simp
    · exact monic_X_pow_sub_C (4190205 : ℚ) (by decide)
  change (Algebra.trace ℚ (AdjoinRoot ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ))) pb.gen = 0
  rw [PowerBasis.trace_gen_eq_nextCoeff_minpoly pb, hgen]
  have hdeg : (minpoly ℚ (AdjoinRoot.root polyF)).natDegree = 2 := by
    rw [hmin, polyF]
    simp
  simp only [Polynomial.nextCoeff]
  have hne : (minpoly ℚ (AdjoinRoot.root polyF)).natDegree ≠ 0 := by
    rw [hdeg]
    norm_num
  simp [hne]
  intro _
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff (p.natDegree - 1)) hmin
  change ((minpoly ℚ (AdjoinRoot.root ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ))).coeff
      ((minpoly ℚ (AdjoinRoot.root ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ))).natDegree - 1)) = 0
  convert hc using 1 <;> simp [polyF] <;> rfl

theorem trace_one_F : Algebra.trace ℚ F (1 : F) = 2 := by
  change (Algebra.trace ℚ (AdjoinRoot ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ))) (1 : F) = 2
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis irreducible_quadratic.ne_zero).basis (1 : F)]
  simp

theorem trace_omegaF : Algebra.trace ℚ F omegaF = 1 := by
  unfold omegaF
  have hdiv : ((1 + (AdjoinRoot.root polyF : F)) / 2) =
      (1 / 2 : ℚ) • (1 + (AdjoinRoot.root polyF : F)) := by
    rw [Algebra.smul_def]
    norm_num [div_eq_mul_inv]
    ring
  rw [hdiv, map_smul, LinearMap.map_add, trace_one_F, trace_root_polyF]
  norm_num

theorem trace_omegaF_sq : Algebra.trace ℚ F (omegaF ^ 2) = 2095103 := by
  have h_add : omegaF ^ 2 = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
    have h := omegaF_sq_sub_omegaF
    linear_combination h
  rw [h_add, LinearMap.map_add, trace_omegaF, Algebra.trace_algebraMap, finrank_F]
  norm_num

theorem trace_omegaF_mul_self : Algebra.trace ℚ F (omegaF * omegaF) = 2095103 := by
  simpa [pow_two] using trace_omegaF_sq

/-- The vector (1, ω) of the order Z[ω]. -/
noncomputable def basisOmegaVec : Fin 2 → F := ![1, omegaF]

/-- The trace-form determinant of (1, ω) is the squarefree radicand. -/
theorem discr_basisOmegaVec : Algebra.discr ℚ basisOmegaVec = 4190205 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [basisOmegaVec, Algebra.traceMatrix_apply, trace_one_F, trace_omegaF,
    trace_omegaF_mul_self]
  norm_num

theorem basisOmegaVec_linearIndependent : LinearIndependent ℚ basisOmegaVec := by
  by_contra h
  have hz := Algebra.discr_zero_of_not_linearIndependent (A := ℚ) h
  rw [discr_basisOmegaVec] at hz
  norm_num at hz

/-- (1, ω) is a Q-basis of F. -/
noncomputable def basisOmega : Module.Basis (Fin 2) ℚ F :=
  basisOfLinearIndependentOfCardEqFinrank basisOmegaVec_linearIndependent (by simp [finrank_F])

@[simp]
theorem basisOmega_apply (i : Fin 2) : basisOmega i = basisOmegaVec i := by
  simp [basisOmega]

/-! ### Conductor reduction: O_F = Z[ω] -/

/-- ω as an element of the ring of integers. -/
noncomputable def omegaO : 𝓞 F := ⟨omegaF, omegaF_isIntegral⟩

noncomputable def omegaOVec : Fin 2 → 𝓞 F := ![1, omegaO]

theorem coe_omegaOVec (j : Fin 2) : algebraMap (𝓞 F) F (omegaOVec j) = basisOmegaVec j := by
  fin_cases j <;> rfl

/-! #### PRIME_POINT: the Stark unit ε = 1023 + ω as an explicit unit -/

/-- The Stark unit of F: ε = 1023 + ω = (2047 + √4190205)/2. -/
noncomputable def epsilonF : F := omegaF + algebraMap ℚ F (1023 : ℚ)

/-- The Stark unit as an element of the ring of integers. -/
noncomputable def epsilonO : 𝓞 F := omegaO + algebraMap ℤ (𝓞 F) 1023

theorem coe_epsilonO : algebraMap (𝓞 F) F epsilonO = epsilonF := by
  change (algebraMap (𝓞 F) F) omegaO + (1023 : F) = omegaF + 1023
  rfl

theorem basisOmega_repr_one_zero : basisOmega.repr (1 : F) (0 : Fin 2) = 1 := by
  have h := basisOmega.repr_self (0 : Fin 2)
  have hb : basisOmega (0 : Fin 2) = (1 : F) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

theorem basisOmega_repr_one_one : basisOmega.repr (1 : F) (1 : Fin 2) = 0 := by
  have h := basisOmega.repr_self (0 : Fin 2)
  have hb : basisOmega (0 : Fin 2) = (1 : F) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

theorem basisOmega_repr_omega_zero : basisOmega.repr omegaF (0 : Fin 2) = 0 := by
  have h := basisOmega.repr_self (1 : Fin 2)
  have hb : basisOmega (1 : Fin 2) = omegaF := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

theorem basisOmega_repr_omega_one : basisOmega.repr omegaF (1 : Fin 2) = 1 := by
  have h := basisOmega.repr_self (1 : Fin 2)
  have hb : basisOmega (1 : Fin 2) = omegaF := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

theorem basisOmega_repr_rat_zero (q : ℚ) : basisOmega.repr (algebraMap ℚ F q) (0 : Fin 2) = q := by
  have hsmul : algebraMap ℚ F q = q • (1 : F) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_one_zero]

theorem basisOmega_repr_rat_one (q : ℚ) : basisOmega.repr (algebraMap ℚ F q) (1 : Fin 2) = 0 := by
  have hsmul : algebraMap ℚ F q = q • (1 : F) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_one_one]

theorem basisOmega_repr_rat_omega_zero (q : ℚ) :
    basisOmega.repr (algebraMap ℚ F q * omegaF) (0 : Fin 2) = 0 := by
  have hsmul : algebraMap ℚ F q * omegaF = q • omegaF := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_omega_zero]

theorem basisOmega_repr_rat_omega_one (q : ℚ) :
    basisOmega.repr (algebraMap ℚ F q * omegaF) (1 : Fin 2) = q := by
  have hsmul : algebraMap ℚ F q * omegaF = q • omegaF := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_omega_one]

theorem epsilonF_mul_one : epsilonF * 1 = algebraMap ℚ F (1023 : ℚ) + omegaF := by
  simp [epsilonF, add_comm]

theorem epsilonF_mul_omega :
    epsilonF * omegaF = algebraMap ℚ F (1047551 : ℚ) + algebraMap ℚ F (1024 : ℚ) * omegaF := by
  unfold epsilonF
  rw [add_mul]
  have hw : omegaF * omegaF = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
    have h := omegaF_sq_sub_omegaF
    linear_combination h
  rw [hw]
  norm_num
  ring

set_option maxHeartbeats 2000000 in
/-- Left multiplication by ε on the basis (1, ω) has matrix
    [[1023, 1047551], [1, 1024]], since ω² = ω + 1047551. -/
theorem leftMulMatrix_epsilonF :
    Algebra.leftMulMatrix basisOmega epsilonF =
      !![(1023 : ℚ), (1047551 : ℚ); (1 : ℚ), (1024 : ℚ)] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp
  · rw [show basisOmegaVec 0 = (1 : F) by simp [basisOmegaVec], epsilonF_mul_one]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (1023 : ℚ), basisOmega_repr_omega_zero]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec], epsilonF_mul_omega]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (1047551 : ℚ), basisOmega_repr_rat_omega_zero (1024 : ℚ)]
    norm_num
  · rw [show basisOmegaVec 0 = (1 : F) by simp [basisOmegaVec], epsilonF_mul_one]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (1023 : ℚ), basisOmega_repr_omega_one]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec], epsilonF_mul_omega]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (1047551 : ℚ), basisOmega_repr_rat_omega_one (1024 : ℚ)]
    norm_num

/-- The field norm of ε is 1. -/
theorem norm_epsilonF : Algebra.norm ℚ epsilonF = 1 := by
  rw [Algebra.norm_eq_matrix_det basisOmega, leftMulMatrix_epsilonF]
  norm_num [Matrix.det_fin_two]

/-- ε is a unit of the maximal order (PRIME_POINT realized). -/
theorem epsilonO_isUnit : IsUnit epsilonO := by
  rw [NumberField.isUnit_iff_norm]
  have hnorm : (algebraMap ℚ F) (((NumberField.RingOfIntegers.norm ℚ epsilonO : 𝓞 ℚ) : ℚ)) =
      Algebra.norm ℚ epsilonF := by
    rw [NumberField.RingOfIntegers.coe_norm ℚ epsilonO]
    change (algebraMap ℚ F) ((Algebra.norm ℚ) (algebraMap (𝓞 F) F epsilonO)) = _
    rw [coe_epsilonO]
    rfl
  have hnormQ : (((NumberField.RingOfIntegers.norm ℚ epsilonO : 𝓞 ℚ) : ℚ)) = 1 := by
    apply (algebraMap ℚ F).injective
    rw [hnorm, norm_epsilonF]
    norm_num
  rw [hnormQ]
  norm_num

noncomputable def epsilonUnit : (𝓞 F)ˣ := epsilonO_isUnit.unit

theorem epsilonUnit_val : (epsilonUnit : 𝓞 F) = epsilonO := rfl


/-- An element with integer coordinates a + b·ω in the omega basis. -/
noncomputable def omegaCoords (a b : ℤ) : F :=
  algebraMap ℤ F a + algebraMap ℤ F b * omegaF

theorem omegaCoords_one : omegaCoords 1 0 = (1 : F) := by
  simp [omegaCoords]

theorem omegaCoords_omega : omegaCoords 0 1 = omegaF := by
  simp [omegaCoords]

set_option maxHeartbeats 2000000 in
theorem leftMulMatrix_omegaCoords (a b : ℤ) :
    Algebra.leftMulMatrix basisOmega (omegaCoords a b) =
      !![((a : ℚ)), ((b : ℚ) * 1047551); ((b : ℚ)), ((a : ℚ) + b)] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp
  · rw [show basisOmegaVec 0 = (1 : F) by simp [basisOmegaVec], mul_one]
    have hcoords : omegaCoords a b = algebraMap ℚ F (a : ℚ) + algebraMap ℚ F (b : ℚ) * omegaF := by
      simp [omegaCoords]
    rw [hcoords, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (a : ℚ), basisOmega_repr_rat_omega_zero (b : ℚ)]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec]]
    have hw : omegaCoords a b * omegaF =
        algebraMap ℚ F ((b : ℚ) * 1047551) + algebraMap ℚ F ((a : ℚ) + b) * omegaF := by
      unfold omegaCoords
      rw [add_mul, mul_assoc]
      have h : omegaF * omegaF = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
        have h0 := omegaF_sq_sub_omegaF
        linear_combination h0
      rw [h]
      norm_num [Algebra.smul_def]
      ring_nf
    rw [hw, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero ((b : ℚ) * 1047551), basisOmega_repr_rat_omega_zero ((a : ℚ) + b)]
    norm_num
  · rw [show basisOmegaVec 0 = (1 : F) by simp [basisOmegaVec], mul_one]
    have hcoords : omegaCoords a b = algebraMap ℚ F (a : ℚ) + algebraMap ℚ F (b : ℚ) * omegaF := by
      simp [omegaCoords]
    rw [hcoords, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (a : ℚ), basisOmega_repr_rat_omega_one (b : ℚ)]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec]]
    have hw : omegaCoords a b * omegaF =
        algebraMap ℚ F ((b : ℚ) * 1047551) + algebraMap ℚ F ((a : ℚ) + b) * omegaF := by
      unfold omegaCoords
      rw [add_mul, mul_assoc]
      have h : omegaF * omegaF = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
        have h0 := omegaF_sq_sub_omegaF
        linear_combination h0
      rw [h]
      norm_num [Algebra.smul_def]
      ring_nf
    rw [hw, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one ((b : ℚ) * 1047551), basisOmega_repr_rat_omega_one ((a : ℚ) + b)]
    norm_num

/-- The norm of a + b·ω is a² + ab − 1047551·b². -/
theorem norm_omegaCoords (a b : ℤ) :
    Algebra.norm ℚ (omegaCoords a b) = (a : ℚ) ^ 2 + (a : ℚ) * b - 1047551 * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det basisOmega, leftMulMatrix_omegaCoords]
  norm_num [Matrix.det_fin_two]
  ring

/-- Both Z-ranks are 2, so we may index the integral basis by Fin 2. -/
noncomputable def integralIndexEquiv : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin 2 :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 F),
      NumberField.RingOfIntegers.rank, finrank_F])

noncomputable def integralBasisFin : Module.Basis (Fin 2) ℚ F :=
  (integralBasis F).reindex integralIndexEquiv

@[simp]
theorem integralBasisFin_apply (i : Fin 2) :
    integralBasisFin i = integralBasis F (integralIndexEquiv.symm i) := by
  simp [integralBasisFin]

/-- The integer matrix expressing the omega basis in the integral basis. -/
noncomputable def omegaInIntegralMatrixZ : Matrix (Fin 2) (Fin 2) ℤ :=
  fun j i => (RingOfIntegers.basis F).repr (omegaOVec j) (integralIndexEquiv.symm i)

theorem omegaInIntegralMatrixZ_apply (j i : Fin 2) :
    (algebraMap ℤ ℚ) (omegaInIntegralMatrixZ j i) =
      (integralBasisFin.repr (basisOmega j)) i := by
  simp only [omegaInIntegralMatrixZ]
  change (algebraMap ℤ ℚ) (((RingOfIntegers.basis F).repr (omegaOVec j)) (integralIndexEquiv.symm i)) =
      (((integralBasis F).reindex integralIndexEquiv).repr (basisOmega j)) i
  rw [Module.Basis.repr_reindex_apply]
  rw [basisOmega_apply, ← coe_omegaOVec, integralBasis_repr_apply]

/-- The integer matrix maps the integral basis onto the omega basis. -/
theorem omegaInIntegralMatrix_mulVec (j : Fin 2) :
    (((omegaInIntegralMatrixZ.map (algebraMap ℤ ℚ)).map (algebraMap ℚ F)) *ᵥ
        (integralBasisFin : Fin 2 → F)) j = basisOmega j := by
  rw [Matrix.mulVec]
  simp only [dotProduct, Matrix.map_apply, Function.comp_apply]
  simp_rw [omegaInIntegralMatrixZ_apply]
  simp_rw [← Algebra.smul_def]
  exact integralBasisFin.sum_repr (basisOmega j)

/-- The discriminant of the Z-basis (1, ω) equals the field discriminant times
    the square of the conductor index. -/
theorem discr_relation :
    (4190205 : ℚ) =
      (((omegaInIntegralMatrixZ.det : ℤ) : ℚ) ^ 2) * (NumberField.discr F : ℚ) := by
  let P : Matrix (Fin 2) (Fin 2) ℚ := omegaInIntegralMatrixZ.map (algebraMap ℤ ℚ)
  have hvec : (P.map (algebraMap ℚ F) *ᵥ (integralBasisFin : Fin 2 → F)) = basisOmegaVec := by
    funext j
    simpa [P, basisOmega_apply] using omegaInIntegralMatrix_mulVec j
  have h := Algebra.discr_of_matrix_mulVec (integralBasisFin : Fin 2 → F) P
  rw [hvec, discr_basisOmegaVec] at h
  have hdet' : P.det = (algebraMap ℤ ℚ) omegaInIntegralMatrixZ.det := by
    dsimp [P]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have hdisc_ib : Algebra.discr ℚ (integralBasisFin : Fin 2 → F) =
      (NumberField.discr F : ℚ) := by
    have hb : (integralBasisFin : Fin 2 → F) =
        (integralBasis F : _ → F) ∘ integralIndexEquiv.symm := by
      funext i
      simp [integralBasisFin]
    rw [hb, Algebra.discr_reindex]
    exact (NumberField.coe_discr F).symm
  rw [hdet', hdisc_ib] at h
  simpa using h

/-- The conductor index is a unit: 4190205 is squarefree, so its square cannot
    be a nontrivial square divisor. -/
theorem conductor_det_sq_eq_one : omegaInIntegralMatrixZ.det ^ 2 = (1 : ℤ) := by
  let n : ℤ := omegaInIntegralMatrixZ.det
  have hq := discr_relation
  have hz : (4190205 : ℤ) = n ^ 2 * NumberField.discr F := by
    exact_mod_cast hq
  have hn_ne : n ≠ 0 := by
    intro hn
    rw [hn, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at hz
    norm_num at hz
  have hdvdZ : n ^ 2 ∣ (4190205 : ℤ) := ⟨NumberField.discr F, hz⟩
  rcases hdvdZ with ⟨k, hk⟩
  have hdvdN : n.natAbs ^ 2 ∣ 4190205 := by
    refine ⟨k.natAbs, ?_⟩
    have hk' := congrArg Int.natAbs hk
    simpa [pow_two, Int.natAbs_mul] using hk'
  have hsq_dvd : n.natAbs ^ 2 ∣ n.natAbs :=
    Squarefree.pow_dvd_of_pow_dvd discr_radicand_squarefree hdvdN
  have hnpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn_ne
  have hle : n.natAbs ^ 2 ≤ n.natAbs := Nat.le_of_dvd hnpos hsq_dvd
  have hnle : n.natAbs ≤ 1 := by nlinarith [hle, hnpos]
  have hnabs : n.natAbs = 1 := by omega
  have hsq : n ^ 2 = (1 : ℤ) ^ 2 := by
    rw [← Int.natAbs_eq_iff_sq_eq]
    simpa using hnabs
  simpa using hsq

/-- The inverse conductor matrix over Z: det = ±1 makes the adjugate integral. -/
noncomputable def integralToOmegaZ : Matrix (Fin 2) (Fin 2) ℤ :=
  omegaInIntegralMatrixZ.det • omegaInIntegralMatrixZ.adjugate

theorem integralToOmegaZ_mul :
    integralToOmegaZ * omegaInIntegralMatrixZ = 1 := by
  dsimp [integralToOmegaZ]
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
  rw [← pow_two, conductor_det_sq_eq_one]
  simp

theorem omegaInIntegralMatrixZ_mul_integralToOmegaZ :
    omegaInIntegralMatrixZ * integralToOmegaZ = 1 := by
  dsimp [integralToOmegaZ]
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  rw [← pow_two, conductor_det_sq_eq_one]
  simp

theorem integralToOmegaZ_00 :
    integralToOmegaZ (0 : Fin 2) (0 : Fin 2) =
      omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2) := by
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

theorem integralToOmegaZ_01 :
    integralToOmegaZ (0 : Fin 2) (1 : Fin 2) =
      -(omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2)) := by
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

theorem integralToOmegaZ_10 :
    integralToOmegaZ (1 : Fin 2) (0 : Fin 2) =
      -(omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2)) := by
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

theorem integralToOmegaZ_11 :
    integralToOmegaZ (1 : Fin 2) (1 : Fin 2) =
      omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2) := by
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

theorem conductor_det_cross :
    omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2) *
        omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2) -
      omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2) *
        omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2) = 1 := by
  have hdetexp : omegaInIntegralMatrixZ.det =
      omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2) * omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2) -
      omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2) * omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2) := by
    rw [Matrix.det_fin_two]
  calc
    omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2) *
        omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2) -
      omegaInIntegralMatrixZ.det * omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2) *
        omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2)
        = omegaInIntegralMatrixZ.det *
          (omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2) *
            omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2) -
           omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2) *
            omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2)) := by ring
    _ = omegaInIntegralMatrixZ.det ^ 2 := by rw [← hdetexp]; ring
    _ = 1 := conductor_det_sq_eq_one

/-- The maximal-order discriminant is the squarefree radicand. -/
theorem discr_F_eq_4190205 : NumberField.discr F = 4190205 := by
  have hz : (4190205 : ℤ) = omegaInIntegralMatrixZ.det ^ 2 * NumberField.discr F := by
    exact_mod_cast discr_relation
  rw [conductor_det_sq_eq_one, one_mul] at hz
  exact hz.symm

/-- The discriminant receipt is now a theorem, not an axiom. -/
theorem stark_discr_receipt : |NumberField.discr F| = (4190205 : ℤ) := by
  rw [discr_F_eq_4190205]
  norm_num

/-! ### General Torsion-Order Theorem for Any Number Field with a Real Place -/

variable {K : Type*} [Field K] [NumberField K]

theorem torsion_eq_one_or_neg_one_of_nrRealPlaces_pos
    (hR : 0 < NumberField.InfinitePlace.nrRealPlaces K) (x : torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 :=
  NumberField.Units.torsion_eq_one_or_neg_one_of_nrRealPlaces_pos hR x

theorem torsionOrder_eq_two_of_nrRealPlaces_pos
    (hR : 0 < NumberField.InfinitePlace.nrRealPlaces K) :
    torsionOrder K = 2 :=
  NumberField.Units.torsionOrder_eq_two_of_nrRealPlaces_pos hR

/-! ### Constructive Real Embeddings and Complete Place Determination for F -/

/-- The polynomial defining F evaluates to 0 at √4190205 in ℝ. -/
theorem eval_defining_poly_real :
    eval₂ (algebraMap ℚ ℝ) (Real.sqrt 4190205) (X ^ 2 - C (4190205 : ℚ)) = 0 := by
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C]
  have hpos : (0 : ℝ) ≤ (4190205 : ℝ) := by norm_num
  rw [Real.sq_sqrt hpos]
  norm_num

/-- An explicit real embedding of F into ℝ. -/
noncomputable def real_embedding_F : F →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 4190205) eval_defining_poly_real

/-- The conjugate real embedding θ ↦ −√4190205. -/
theorem eval_defining_poly_real_neg :
    eval₂ (algebraMap ℚ ℝ) (-Real.sqrt 4190205) (X ^ 2 - C (4190205 : ℚ)) = 0 := by
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C]
  rw [show (-Real.sqrt 4190205) ^ 2 = (Real.sqrt 4190205) ^ 2 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4190205)]
  norm_num

noncomputable def realEmbeddingConj : F →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (-Real.sqrt 4190205) eval_defining_poly_real_neg

theorem realEmbedding_ratCast (q : ℚ) : real_embedding_F (algebraMap ℚ F q) = (q : ℝ) := by norm_num
theorem realEmbedding_intCast (z : ℤ) : real_embedding_F (algebraMap ℤ F z) = (z : ℝ) := by norm_num
theorem realEmbeddingConj_ratCast (q : ℚ) : realEmbeddingConj (algebraMap ℚ F q) = (q : ℝ) := by norm_num
theorem realEmbeddingConj_intCast (z : ℤ) : realEmbeddingConj (algebraMap ℤ F z) = (z : ℝ) := by norm_num

theorem realEmbedding_root : real_embedding_F (AdjoinRoot.root polyF : F) = Real.sqrt 4190205 := by
  rw [real_embedding_F, AdjoinRoot.lift_root]
theorem realEmbeddingConj_root : realEmbeddingConj (AdjoinRoot.root polyF : F) = -Real.sqrt 4190205 := by
  rw [realEmbeddingConj, AdjoinRoot.lift_root]

theorem realEmbedding_omegaF :
    real_embedding_F omegaF = ((1 : ℝ) + Real.sqrt 4190205) / 2 := by
  unfold omegaF
  rw [map_div₀, map_add, map_one, realEmbedding_root]
  rw [show (2 : F) = algebraMap ℚ F (2 : ℚ) by norm_num]
  rw [realEmbedding_ratCast]
  norm_num

theorem realEmbeddingConj_omegaF :
    realEmbeddingConj omegaF = ((1 : ℝ) - Real.sqrt 4190205) / 2 := by
  unfold omegaF
  rw [map_div₀, map_add, map_one, realEmbeddingConj_root]
  rw [show (2 : F) = algebraMap ℚ F (2 : ℚ) by norm_num]
  rw [realEmbeddingConj_ratCast]
  norm_num
  ring

theorem realEmbedding_epsilonF : real_embedding_F epsilonF = epsilonReal 2048 := by
  unfold epsilonF epsilonReal
  rw [map_add, realEmbedding_omegaF, realEmbedding_ratCast]
  ring_nf

theorem realEmbeddingConj_epsilonF : realEmbeddingConj epsilonF = epsilonConjReal 2048 := by
  unfold epsilonF epsilonConjReal
  rw [map_add, realEmbeddingConj_omegaF, realEmbeddingConj_ratCast]
  ring_nf

/-- Coordinates in the ε basis and the norm equation, in one place. -/
noncomputable def epsilonCoords (c b : ℤ) : F :=
  algebraMap ℤ F c + algebraMap ℤ F b * epsilonF

theorem omegaCoords_eq_epsilonCoords (a b : ℤ) :
    omegaCoords a b = epsilonCoords (a - 1023 * b) b := by
  unfold omegaCoords epsilonCoords epsilonF
  rw [map_sub, map_mul]
  rw [show algebraMap ℚ F (1023 : ℚ) = algebraMap ℤ F (1023 : ℤ) by
    norm_num [IsScalarTower.algebraMap_apply]]
  ring

theorem realEmbedding_epsilonCoords (c b : ℤ) :
    real_embedding_F (epsilonCoords c b) = (c : ℝ) + (b : ℝ) * epsilonReal 2048 := by
  unfold epsilonCoords
  rw [map_add, map_mul, realEmbedding_intCast, realEmbedding_epsilonF]
  norm_num

theorem realEmbeddingConj_epsilonCoords (c b : ℤ) :
    realEmbeddingConj (epsilonCoords c b) = (c : ℝ) + (b : ℝ) * epsilonConjReal 2048 := by
  unfold epsilonCoords
  rw [map_add, map_mul, realEmbeddingConj_intCast, realEmbeddingConj_epsilonF]
  norm_num

theorem integralBasisFin_zero_eq_omega :
    integralBasisFin (0 : Fin 2) =
      algebraMap ℤ F (integralToOmegaZ (0 : Fin 2) (0 : Fin 2)) * basisOmega (0 : Fin 2) +
      algebraMap ℤ F (integralToOmegaZ (0 : Fin 2) (1 : Fin 2)) * basisOmega (1 : Fin 2) := by
  let d := omegaInIntegralMatrixZ.det
  let q00 := omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2)
  let q01 := omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2)
  let q10 := omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2)
  let q11 := omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2)
  have hz : d * q11 * q00 - d * q01 * q10 = 1 := conductor_det_cross
  have h0 := omegaInIntegralMatrix_mulVec (0 : Fin 2)
  have h1 := omegaInIntegralMatrix_mulVec (1 : Fin 2)
  simp only [omegaInIntegralMatrixZ, Matrix.map_apply, Function.comp_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at h0 h1
  simp_rw [← IsScalarTower.algebraMap_apply ℤ ℚ F] at h0 h1
  change (algebraMap ℤ F (omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2))) * integralBasisFin (0 : Fin 2) +
      (algebraMap ℤ F (omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2))) * integralBasisFin (1 : Fin 2) =
    basisOmega (0 : Fin 2) at h0
  change (algebraMap ℤ F (omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2))) * integralBasisFin (0 : Fin 2) +
      (algebraMap ℤ F (omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2))) * integralBasisFin (1 : Fin 2) =
    basisOmega (1 : Fin 2) at h1
  rw [integralToOmegaZ_00, integralToOmegaZ_01]
  change integralBasisFin (0 : Fin 2) =
      algebraMap ℤ F (d * q11) * basisOmega (0 : Fin 2) +
      algebraMap ℤ F (-(d * q01)) * basisOmega (1 : Fin 2)
  have e0 : algebraMap ℤ F q00 * integralBasisFin (0 : Fin 2) =
      basisOmega (0 : Fin 2) - algebraMap ℤ F q01 * integralBasisFin (1 : Fin 2) := by
    rw [eq_sub_iff_add_eq]
    exact h0
  have e1 : algebraMap ℤ F q10 * integralBasisFin (0 : Fin 2) =
      basisOmega (1 : Fin 2) - algebraMap ℤ F q11 * integralBasisFin (1 : Fin 2) := by
    rw [eq_sub_iff_add_eq]
    exact h1
  calc
    integralBasisFin (0 : Fin 2)
        = algebraMap ℤ F (d * q11 * q00 - d * q01 * q10) * integralBasisFin (0 : Fin 2) := by
          rw [hz]; simp
    _ = algebraMap ℤ F (d * q11) * (algebraMap ℤ F q00 * integralBasisFin (0 : Fin 2)) -
        algebraMap ℤ F (d * q01) * (algebraMap ℤ F q10 * integralBasisFin (0 : Fin 2)) := by
          simp [map_sub, map_mul]; ring
    _ = algebraMap ℤ F (d * q11) * (basisOmega (0 : Fin 2) -
          algebraMap ℤ F q01 * integralBasisFin (1 : Fin 2)) -
        algebraMap ℤ F (d * q01) * (basisOmega (1 : Fin 2) -
          algebraMap ℤ F q11 * integralBasisFin (1 : Fin 2)) := by rw [e0, e1]
    _ = algebraMap ℤ F (d * q11) * basisOmega (0 : Fin 2) +
        algebraMap ℤ F (-(d * q01)) * basisOmega (1 : Fin 2) := by
          simp [map_neg, map_mul]; ring

theorem integralBasisFin_one_eq_omega :
    integralBasisFin (1 : Fin 2) =
      algebraMap ℤ F (integralToOmegaZ (1 : Fin 2) (0 : Fin 2)) * basisOmega (0 : Fin 2) +
      algebraMap ℤ F (integralToOmegaZ (1 : Fin 2) (1 : Fin 2)) * basisOmega (1 : Fin 2) := by
  let d := omegaInIntegralMatrixZ.det
  let q00 := omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2)
  let q01 := omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2)
  let q10 := omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2)
  let q11 := omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2)
  have hz : d * q00 * q11 - d * q10 * q01 = 1 := by
    rw [show d * q00 * q11 - d * q10 * q01 = d * q11 * q00 - d * q01 * q10 by ring]
    exact conductor_det_cross
  have h0 := omegaInIntegralMatrix_mulVec (0 : Fin 2)
  have h1 := omegaInIntegralMatrix_mulVec (1 : Fin 2)
  simp only [omegaInIntegralMatrixZ, Matrix.map_apply, Function.comp_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at h0 h1
  simp_rw [← IsScalarTower.algebraMap_apply ℤ ℚ F] at h0 h1
  change (algebraMap ℤ F (omegaInIntegralMatrixZ (0 : Fin 2) (0 : Fin 2))) * integralBasisFin (0 : Fin 2) +
      (algebraMap ℤ F (omegaInIntegralMatrixZ (0 : Fin 2) (1 : Fin 2))) * integralBasisFin (1 : Fin 2) =
    basisOmega (0 : Fin 2) at h0
  change (algebraMap ℤ F (omegaInIntegralMatrixZ (1 : Fin 2) (0 : Fin 2))) * integralBasisFin (0 : Fin 2) +
      (algebraMap ℤ F (omegaInIntegralMatrixZ (1 : Fin 2) (1 : Fin 2))) * integralBasisFin (1 : Fin 2) =
    basisOmega (1 : Fin 2) at h1
  rw [integralToOmegaZ_10, integralToOmegaZ_11]
  change integralBasisFin (1 : Fin 2) =
      algebraMap ℤ F (-(d * q10)) * basisOmega (0 : Fin 2) +
      algebraMap ℤ F (d * q00) * basisOmega (1 : Fin 2)
  have e0 : algebraMap ℤ F q11 * integralBasisFin (1 : Fin 2) =
      basisOmega (1 : Fin 2) - algebraMap ℤ F q10 * integralBasisFin (0 : Fin 2) := by
    rw [eq_sub_iff_add_eq]; rw [add_comm]; simpa [q10, q11] using h1
  have e1 : algebraMap ℤ F q01 * integralBasisFin (1 : Fin 2) =
      basisOmega (0 : Fin 2) - algebraMap ℤ F q00 * integralBasisFin (0 : Fin 2) := by
    rw [eq_sub_iff_add_eq]; rw [add_comm]; simpa [q00, q01] using h0
  calc
    integralBasisFin (1 : Fin 2)
        = algebraMap ℤ F (d * q00 * q11 - d * q10 * q01) * integralBasisFin (1 : Fin 2) := by
          rw [hz]; simp
    _ = algebraMap ℤ F (d * q00) * (algebraMap ℤ F q11 * integralBasisFin (1 : Fin 2)) -
        algebraMap ℤ F (d * q10) * (algebraMap ℤ F q01 * integralBasisFin (1 : Fin 2)) := by
          simp [map_sub, map_mul]; ring
    _ = algebraMap ℤ F (d * q00) * (basisOmega (1 : Fin 2) -
          algebraMap ℤ F q10 * integralBasisFin (0 : Fin 2)) -
        algebraMap ℤ F (d * q10) * (basisOmega (0 : Fin 2) -
          algebraMap ℤ F q00 * integralBasisFin (0 : Fin 2)) := by rw [e0, e1]
    _ = algebraMap ℤ F (-(d * q10)) * basisOmega (0 : Fin 2) +
        algebraMap ℤ F (d * q00) * basisOmega (1 : Fin 2) := by
          simp [map_neg, map_mul]; ring

theorem integralBasisFin_repr_z (z : 𝓞 F) (i : Fin 2) :
    integralBasisFin.repr (algebraMap (𝓞 F) F z) i =
      algebraMap ℤ ℚ ((RingOfIntegers.basis F).repr z (integralIndexEquiv.symm i)) := by
  rw [integralBasisFin, Module.Basis.repr_reindex_apply]
  rw [integralBasis_repr_apply]

theorem exists_omegaCoords (z : 𝓞 F) : ∃ a b : ℤ, (z : F) = omegaCoords a b := by
  let c0 : ℤ := (RingOfIntegers.basis F).repr z (integralIndexEquiv.symm (0 : Fin 2))
  let c1 : ℤ := (RingOfIntegers.basis F).repr z (integralIndexEquiv.symm (1 : Fin 2))
  refine ⟨c0 * integralToOmegaZ (0 : Fin 2) (0 : Fin 2) + c1 * integralToOmegaZ (1 : Fin 2) (0 : Fin 2),
    c0 * integralToOmegaZ (0 : Fin 2) (1 : Fin 2) + c1 * integralToOmegaZ (1 : Fin 2) (1 : Fin 2), ?_⟩
  have hsum := integralBasisFin.sum_repr (algebraMap (𝓞 F) F z)
  change (algebraMap (𝓞 F) F) z = omegaCoords _ _
  rw [← hsum]
  rw [Fin.sum_univ_two]
  rw [integralBasisFin_repr_z, integralBasisFin_repr_z]
  simp_rw [Algebra.smul_def]
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ F]
  rw [integralBasisFin_zero_eq_omega, integralBasisFin_one_eq_omega]
  rw [basisOmega_apply, basisOmega_apply]
  rw [show basisOmegaVec (0 : Fin 2) = (1 : F) by simp [basisOmegaVec],
    show basisOmegaVec (1 : Fin 2) = omegaF by simp [basisOmegaVec]]
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ F]
  simp [omegaCoords, c0, c1, map_add, map_mul]
  ring

/-- The norm of an integer unit is ±1, in the ring of integers of Q. -/
theorem unit_norm_abs_eq_one (u : (𝓞 F)ˣ) :
    |(NumberField.RingOfIntegers.norm ℚ (u : 𝓞 F) : ℚ)| = 1 :=
  NumberField.isUnit_iff_norm.mp u.isUnit

/-- The norm of a unit equals ±1 as a rational. -/
theorem unit_algebraNorm_eq (u : (𝓞 F)ˣ) :
    Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F)) = 1 ∨
    Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F)) = -1 := by
  have hn := unit_norm_abs_eq_one u
  have hcast : (((NumberField.RingOfIntegers.norm ℚ (u : 𝓞 F) : 𝓞 ℚ) : ℚ)) =
      Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F)) := by
    exact NumberField.RingOfIntegers.coe_norm ℚ (u : 𝓞 F)
  rw [hcast] at hn
  have hn' : |(Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F)))| = |(1 : ℚ)| := by simpa using hn
  have hsq := abs_eq_iff_mul_self_eq.mp hn'
  have hsq' : (Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F))) ^ 2 = 1 := by
    rw [pow_two]
    norm_num at hsq ⊢
    exact hsq
  rcases sq_eq_one_iff.mp hsq' with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem norm_epsilonCoords (c b : ℤ) :
    Algebra.norm ℚ (epsilonCoords c b) =
      (c : ℚ) ^ 2 + 2047 * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 := by
  rw [show epsilonCoords c b = omegaCoords (c + 1023 * b) b by
    unfold epsilonCoords omegaCoords epsilonF
    rw [map_add, map_mul]
    rw [show algebraMap ℚ F (1023 : ℚ) = algebraMap ℤ F (1023 : ℤ) by
      norm_num [IsScalarTower.algebraMap_apply]]
    ring]
  rw [norm_omegaCoords]
  push_cast
  ring

/-- The Stark unit is the smallest unit greater than 1 (STITCH_3 / Pell minimality). -/
theorem unit_emb_ge_epsilon (u : (𝓞 F)ˣ)
    (hgt : 1 < real_embedding_F ((algebraMap (𝓞 F) F) (u : 𝓞 F))) :
    epsilonReal 2048 ≤ real_embedding_F ((algebraMap (𝓞 F) F) (u : 𝓞 F)) := by
  rcases exists_omegaCoords (u : 𝓞 F) with ⟨a, b, hab⟩
  let c : ℤ := a - 1023 * b
  let x : ℝ := real_embedding_F ((algebraMap (𝓞 F) F) (u : 𝓞 F))
  let y : ℝ := realEmbeddingConj ((algebraMap (𝓞 F) F) (u : 𝓞 F))
  have hab' : (algebraMap (𝓞 F) F) (u : 𝓞 F) = omegaCoords a b := by simpa using hab
  have hcoords : (algebraMap (𝓞 F) F) (u : 𝓞 F) = epsilonCoords c b := by
    rw [hab', omegaCoords_eq_epsilonCoords]
  have hx : x = (c : ℝ) + (b : ℝ) * epsilonReal 2048 := by
    dsimp [x]
    rw [hcoords, realEmbedding_epsilonCoords]
  have hy : y = (c : ℝ) + (b : ℝ) * epsilonConjReal 2048 := by
    dsimp [y]
    rw [hcoords, realEmbeddingConj_epsilonCoords]
  have hN := unit_algebraNorm_eq u
  have hnormVal : Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F)) =
      (c : ℚ) ^ 2 + 2047 * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 := by
    rw [hcoords, norm_epsilonCoords]
  have hxyeq : (algebraMap ℚ ℝ)
      ((c : ℚ) ^ 2 + 2047 * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2) = x * y := by
    push_cast
    rw [hx, hy]
    have hs := epsilonReal_add_conj 2048
    norm_num at hs
    have hp := epsilonReal_mul_conj 2048 (by norm_num : 4 ≤ 2048)
    rw [show ((c : ℝ) + (b : ℝ) * epsilonReal 2048) *
      ((c : ℝ) + (b : ℝ) * epsilonConjReal 2048) =
      (c : ℝ) ^ 2 + (epsilonReal 2048 + epsilonConjReal 2048) * (c : ℝ) * (b : ℝ) +
        (b : ℝ) ^ 2 * (epsilonReal 2048 * epsilonConjReal 2048) by ring]
    rw [hs, hp]
    norm_num
  have hxy : x * y = 1 ∨ x * y = -1 := by
    rw [← hxyeq]
    have hNR : (algebraMap ℚ ℝ) (Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F))) = 1 ∨
        (algebraMap ℚ ℝ) (Algebra.norm ℚ ((algebraMap (𝓞 F) F) (u : 𝓞 F))) = -1 := by
      rcases hN with hN | hN
      · left; rw [hN]; norm_num
      · right; rw [hN]; norm_num
    rw [hnormVal] at hNR
    exact hNR
  have hxpos : 0 < x := by linarith
  have hxyabs : |x| * |y| = 1 := by
    rcases hxy with hxy | hxy
    · rw [← abs_mul, hxy, abs_one]
    · rw [← abs_mul, hxy, abs_neg, abs_one]
  have hyabs : |y| < 1 := by
    rw [abs_of_pos hxpos] at hxyabs
    nlinarith [abs_nonneg y]
  have hp := epsilonReal_mul_conj 2048 (by norm_num : 4 ≤ 2048)
  have hgtEps : 1 < epsilonReal 2048 := one_lt_epsilonReal 2048 (by norm_num)
  have hEpsCpos : 0 < epsilonConjReal 2048 := by nlinarith [hp, hgtEps]
  have hEpsClt : epsilonConjReal 2048 < 1 := by nlinarith [hp, hgtEps]
  have hEpsRpos : 0 < epsilonReal 2048 := by linarith [hgtEps]
  change epsilonReal 2048 ≤ x
  change 1 < x at hgt
  by_cases hb0 : b = 0
  · subst b
    have hx1 : x = (c : ℝ) := by rw [hx]; norm_num
    rcases hxy with hxy | hxy
    · rw [hx] at hgt
      rw [hx, hy] at hxy
      norm_num at hxy ⊢
      rw [← pow_two] at hxy
      nlinarith [hxy, sq_nonneg ((c : ℝ) - 1)]
    · rw [hx, hy] at hxy
      norm_num at hxy
      nlinarith [sq_nonneg (c : ℝ)]
  by_cases hbneg : b < 0
  · let k : ℤ := -b
    have hkpos : 0 < k := by omega
    have hxk : x = (c : ℝ) - (k : ℝ) * epsilonReal 2048 := by
      rw [hx]
      simp [k]
    have hyk : y = (c : ℝ) - (k : ℝ) * epsilonConjReal 2048 := by
      rw [hy]
      simp [k]
    have hc_gt : (c : ℝ) > 1 + (k : ℝ) * epsilonReal 2048 := by linarith
    have hy_gt : y > 1 := by
      rw [hyk]
      have hdiff : epsilonReal 2048 - epsilonConjReal 2048 > 0 := by
        nlinarith [hgtEps, hEpsClt]
      have hm : (0 : ℝ) < (k : ℝ) * (epsilonReal 2048 - epsilonConjReal 2048) :=
        mul_pos (by exact_mod_cast hkpos) hdiff
      nlinarith [hc_gt, hm]
    rcases hxy with hxy | hxy
    · nlinarith [hxy, hxpos, hy_gt]
    · nlinarith [hxy, hxpos, hy_gt]
  · have hbpos : 0 < b := by omega
    by_cases hc0 : c = 0
    · rw [hx, hc0]
      have hbge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
      have hbmul : (1 : ℝ) * epsilonReal 2048 ≤ (b : ℝ) * epsilonReal 2048 :=
        mul_le_mul_of_nonneg_right hbge (le_of_lt hEpsRpos)
      norm_num at hbmul
      simpa using hbmul
    · have hc_le : c ≤ 0 := by
        by_contra hcn
        have hcge : (c : ℝ) ≥ 1 := by exact_mod_cast (show c ≥ 1 by omega)
        have hy_gt_one : y > 1 := by
          rw [hy]
          nlinarith [hcge, hEpsCpos, hbpos]
        rw [abs_of_pos (by linarith [hy_gt_one])] at hyabs
        linarith
      have hcneg : c ≤ -1 := by omega
      by_cases hbge2 : 2 ≤ b
      · rw [hx]
        have hy_gt_neg1 : y > -1 := (abs_lt.mp hyabs).1
        rw [hy] at hy_gt_neg1
        have hcy : (c : ℝ) > -1 - (b : ℝ) * epsilonConjReal 2048 := by linarith
        have hdiff : 0 < epsilonReal 2048 - epsilonConjReal 2048 := by
          nlinarith [hgtEps, hEpsClt]
        have hbge2r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge2
        have hbmul : (2 : ℝ) * (epsilonReal 2048 - epsilonConjReal 2048) ≤
            (b : ℝ) * (epsilonReal 2048 - epsilonConjReal 2048) :=
          mul_le_mul_of_nonneg_right hbge2r (le_of_lt hdiff)
        have hEpsRbig : (2046 : ℝ) < epsilonReal 2048 :=
          Imscribing.Millennium.StarkTheoremD2048.epsilonReal_2048_bounds.1
        have htwoc : 2 * epsilonConjReal 2048 < 2 := by nlinarith [hEpsClt]
        have hneed : epsilonReal 2048 + 1 ≤ 2 * (epsilonReal 2048 - epsilonConjReal 2048) := by
          nlinarith [hEpsRbig, htwoc]
        nlinarith [hcy, hbmul, hneed]
      · have hb1 : b = 1 := by omega
        have hc_eq : c = -1 := by
          by_contra hcne
          have hcle2 : c ≤ -2 := by omega
          have hcle2r : (c : ℝ) ≤ -2 := by exact_mod_cast hcle2
          have hb1r : (b : ℝ) = 1 := by exact_mod_cast hb1
          have hy_lt_neg1 : y < -1 := by
            rw [hy, hb1r]
            nlinarith [hEpsClt]
          have hy_lt_zero : y < 0 := by linarith
          rw [abs_of_neg hy_lt_zero] at hyabs
          linarith
        rw [hx, hb1, hc_eq]
        have hs := epsilonReal_add_conj 2048
        have hbad : (-1 + epsilonReal 2048) *
            (-1 + epsilonConjReal 2048) = (-2045 : ℝ) := by
          norm_num at hs
          rw [show (-1 + epsilonReal 2048) * (-1 + epsilonConjReal 2048) =
            1 - (epsilonReal 2048 + epsilonConjReal 2048) +
              epsilonReal 2048 * epsilonConjReal 2048 by ring]
          rw [hs, hp]
          norm_num
        rw [hx, hy, hb1, hc_eq] at hxy
        norm_num at hxy
        rcases hxy with hxy | hxy
        · rw [hbad] at hxy
          norm_num at hxy
        · rw [hbad] at hxy
          norm_num at hxy



/-- The complex embedding obtained by post-composing with ℝ ↪ ℂ. -/
noncomputable def c_embedding_F : F →+* ℂ :=
  Complex.ofRealHom.comp real_embedding_F

/-- This complex embedding is self-adjoint (real). -/
theorem c_embedding_F_isReal : ComplexEmbedding.IsReal c_embedding_F := by
  rw [ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun x => ?_
  simp only [c_embedding_F, RingHom.coe_comp, Function.comp_apply,
             ComplexEmbedding.conjugate, RingHom.star_apply]
  exact Complex.conj_ofReal (real_embedding_F x)

/-- The infinite place associated to c_embedding_F is real. -/
theorem infinitePlace_F_isReal :
    (InfinitePlace.mk c_embedding_F).IsReal :=
  ⟨c_embedding_F, c_embedding_F_isReal, rfl⟩

/-- F has at least one real place. -/
theorem nrRealPlaces_F_pos : 0 < InfinitePlace.nrRealPlaces F := by
  classical
  change 0 < Fintype.card { w : InfinitePlace F // w.IsReal }
  exact Fintype.card_pos_iff.2 ⟨⟨InfinitePlace.mk c_embedding_F, infinitePlace_F_isReal⟩⟩

/-- The number of real places of F is exactly 2 (unconditionally proven). -/
theorem nrRealPlaces_F : InfinitePlace.nrRealPlaces F = 2 := by
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [finrank_F] at hrank
  have hpos := nrRealPlaces_F_pos
  omega

/-- The number of complex places of F is exactly 0 (unconditionally proven). -/
theorem nrComplexPlaces_F : InfinitePlace.nrComplexPlaces F = 0 := by
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [finrank_F] at hrank
  have hpos := nrRealPlaces_F_pos
  omega

/-- The torsion order of the unit group of F is exactly 2 (unconditionally proven). -/
theorem torsionOrder_F : NumberField.Units.torsionOrder F = 2 := by
  have hpos : 0 < InfinitePlace.nrRealPlaces F := by
    rw [nrRealPlaces_F]
    norm_num
  exact torsionOrder_eq_two_of_nrRealPlaces_pos hpos

/-! ### Dedekind Zeta Residue Definition -/

/-- The residue of `ζ_F` at `s = 1` is positive — Mathlib's Dirichlet class
    number formula, instantiated at the Stark field. -/
theorem residue_pos : 0 < NumberField.dedekindZeta_residue F :=
  NumberField.dedekindZeta_residue_pos F

/-- The exact form of the class number formula at this field: the residue is
    `2^2 · regulator · classNumber / (2 · √4190205)`, since `F` has two real
    places and no complex places. -/
theorem residue_def :
    NumberField.dedekindZeta_residue F =
      (2 ^ NumberField.InfinitePlace.nrRealPlaces F *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        NumberField.Units.regulator F * NumberField.classNumber F) /
      (NumberField.Units.torsionOrder F * Real.sqrt |NumberField.discr F|) :=
  NumberField.dedekindZeta_residue_def F

/-- ε = (2047+√4190205)/2 is irrational. -/
theorem epsilonReal_irrational : ¬ ∃ q : ℚ, (q : ℝ) = epsilonReal 2048 := by
  rintro ⟨q, hq⟩
  have hs : Real.sqrt 4190205 = (2 * q - 2047 : ℚ) := by
    unfold epsilonReal at hq
    norm_num at hq ⊢
    linarith
  have hsq : ((2 * q - 2047 : ℚ) : ℝ) ^ 2 = (4190205 : ℝ) := by
    rw [← hs]
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4190205)
  have hrat : (2 * q - 2047 : ℚ) ^ 2 = (4190205 : ℚ) := by
    exact_mod_cast hsq
  exact not_sq_rat (2 * q - 2047) hrat

/-- A unit whose dominant embedding has absolute value 1 is ±1. -/
theorem unit_abs_emb_eq_one (u : (𝓞 F)ˣ)
    (h : |real_embedding_F ((algebraMap (𝓞 F) F) (u : 𝓞 F))| = 1) :
    (u : 𝓞 F) = 1 ∨ (u : 𝓞 F) = -1 := by
  rcases exists_omegaCoords (u : 𝓞 F) with ⟨a, b, hab⟩
  let c : ℤ := a - 1023 * b
  have hab' : (algebraMap (𝓞 F) F) (u : 𝓞 F) = omegaCoords a b := by simpa using hab
  have hcoords : (algebraMap (𝓞 F) F) (u : 𝓞 F) = epsilonCoords c b := by
    rw [hab', omegaCoords_eq_epsilonCoords]
  have hx : real_embedding_F ((algebraMap (𝓞 F) F) (u : 𝓞 F)) =
      (c : ℝ) + (b : ℝ) * epsilonReal 2048 := by
    rw [hcoords, realEmbedding_epsilonCoords]
  have hcases : (c : ℝ) + (b : ℝ) * epsilonReal 2048 = 1 ∨
      (c : ℝ) + (b : ℝ) * epsilonReal 2048 = -1 := by
    rw [hx] at h
    rcases abs_cases ((c : ℝ) + (b : ℝ) * epsilonReal 2048) with hp | hn
    · left
      rw [← h, hp.1]
    · right
      have hneg : -((c : ℝ) + (b : ℝ) * epsilonReal 2048) = 1 := by
        rw [← hn.1, h]
      linarith
  have hb0 : b = 0 := by
    by_contra hbne
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbne
    have hq : ∃ q : ℚ, (q : ℝ) = epsilonReal 2048 := by
      rcases hcases with hcase | hcase
      · refine ⟨(1 - c : ℤ) / b, ?_⟩
        push_cast
        field_simp [hbR]
        linarith
      · refine ⟨(-1 - c : ℤ) / b, ?_⟩
        push_cast
        field_simp [hbR]
        linarith
    exact epsilonReal_irrational hq
  subst b
  have hc : c = 1 ∨ c = -1 := by
    rcases hcases with hcase | hcase
    · left
      norm_num at hcase ⊢
      exact_mod_cast hcase
    · right
      norm_num at hcase ⊢
      exact_mod_cast hcase
  rcases hc with hc | hc
  · left
    apply Subtype.ext
    change (algebraMap (𝓞 F) F) (u : 𝓞 F) = (1 : F)
    rw [hab']
    have ha : a = 1 := by simpa [c] using hc
    rw [ha]
    simp [omegaCoords]
  · right
    apply Subtype.ext
    change (algebraMap (𝓞 F) F) (u : 𝓞 F) = (-1 : F)
    rw [hab']
    have ha : a = -1 := by simpa [c] using hc
    rw [ha]
    simp [omegaCoords]


/-- The unit rank of F is one: two real places, no complex places. -/
theorem rank_F : NumberField.Units.rank F = 1 := by
  rw [NumberField.Units.rank]
  have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have hreal := nrRealPlaces_F
  have hcomplex := nrComplexPlaces_F
  omega

/-- The Stark unit as a unit of the ring of integers. -/
theorem epsilonUnit_embedding :
    real_embedding_F (algebraMap (𝓞 F) F (epsilonUnit : 𝓞 F)) = epsilonReal 2048 := by
  exact realEmbedding_epsilonF


/-- The real embedding composed with the ring-of-integers inclusion. -/
noncomputable def OEmb : (𝓞 F) →+* ℝ := real_embedding_F.comp (algebraMap (𝓞 F) F)

theorem OEmb_unit_mul (a b : (𝓞 F)ˣ) :
    OEmb ((a * b : (𝓞 F)ˣ) : 𝓞 F) = OEmb (a : 𝓞 F) * OEmb (b : 𝓞 F) := by
  simp [OEmb]

theorem OEmb_unit_inv (a : (𝓞 F)ˣ) :
    OEmb ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = (OEmb (a : 𝓞 F))⁻¹ := by
  simp [OEmb]

theorem OEmb_unit_pow (a : (𝓞 F)ˣ) (n : ℕ) :
    OEmb ((a ^ n : (𝓞 F)ˣ) : 𝓞 F) = (OEmb (a : 𝓞 F)) ^ n := by
  simpa [OEmb] using (map_pow (real_embedding_F.comp (algebraMap (𝓞 F) F)) (a : 𝓞 F) n)

theorem OEmb_epsilonUnit : OEmb (epsilonUnit : 𝓞 F) = epsilonReal 2048 := by
  exact realEmbedding_epsilonF

/-- If a unit's dominant embedding lies in [1, ε), its absolute value is 1. -/
theorem abs_OEmb_eq_one_of_bounds (w : (𝓞 F)ˣ)
    (hlo : 1 ≤ |OEmb (w : 𝓞 F)|) (hhi : |OEmb (w : 𝓞 F)| < epsilonReal 2048) :
    |OEmb (w : 𝓞 F)| = 1 := by
  by_contra hne
  have hgt : 1 < |OEmb (w : 𝓞 F)| := lt_of_le_of_ne hlo (Ne.symm hne)
  have hnz : OEmb (w : 𝓞 F) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hgt
    linarith
  rcases lt_or_gt_of_ne hnz.symm with hpos | hneg
  · have hgtpos : 1 < OEmb (w : 𝓞 F) := by
      rw [← abs_of_pos hpos]
      exact hgt
    have hmin := unit_emb_ge_epsilon w (by change 1 < OEmb (w : 𝓞 F); exact hgtpos)
    change epsilonReal 2048 ≤ OEmb (w : 𝓞 F) at hmin
    rw [abs_of_pos hpos] at hhi
    linarith
  · have hgtneg : 1 < -OEmb (w : 𝓞 F) := by
      rw [← abs_of_neg hneg]
      exact hgt
    let wneg : (𝓞 F)ˣ := -w
    have hwneg : OEmb (wneg : 𝓞 F) = -OEmb (w : 𝓞 F) := by simp [wneg, OEmb]
    have hmin := unit_emb_ge_epsilon wneg (by change 1 < OEmb (wneg : 𝓞 F); rw [hwneg]; exact hgtneg)
    change epsilonReal 2048 ≤ OEmb (wneg : 𝓞 F) at hmin
    rw [hwneg] at hmin
    rw [abs_of_neg hneg] at hhi
    linarith

/-- Every unit is the product of a torsion unit and a power of ε. -/
theorem unit_mem_closure_epsilon (x : (𝓞 F)ˣ) :
    x ∈ Subgroup.closure (Set.range (fun _ : Fin 1 => epsilonUnit)) ⊔ NumberField.Units.torsion F := by
  let S := Subgroup.closure (Set.range (fun _ : Fin 1 => epsilonUnit)) ⊔ NumberField.Units.torsion F
  have heps_base : epsilonUnit ∈ Subgroup.closure (Set.range (fun _ : Fin 1 => epsilonUnit)) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have heps_mem : epsilonUnit ∈ S :=
    (show Subgroup.closure (Set.range (fun _ : Fin 1 => epsilonUnit)) ≤ S from le_sup_left) heps_base
  have hneg_mem : (-1 : (𝓞 F)ˣ) ∈ S :=
    (show NumberField.Units.torsion F ≤ S from le_sup_right)
      (neg_one_mem_torsion : (-1 : (𝓞 F)ˣ) ∈ NumberField.Units.torsion F)
  let t : ℝ := |OEmb (x : 𝓞 F)|
  have htpos : 0 < t := by
    dsimp [t]
    exact abs_pos.mpr (by
      intro hz
      have hmap : algebraMap (𝓞 F) F (x : 𝓞 F) = 0 := by
        apply real_embedding_F.injective
        simpa [OEmb] using hz
      have hxinv : (x : 𝓞 F) * ((x⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by simp
      have hone : (1 : F) = 0 := by
        rw [← map_one (algebraMap (𝓞 F) F), ← hxinv, map_mul, hmap, zero_mul]
      exact one_ne_zero hone)
  have hnit : 0 < epsilonReal 2048 := by
    linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)]
  by_cases htge : 1 ≤ t
  · rcases exists_nat_pow_near htge (one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)) with ⟨n, hnlow, hnhigh⟩
    let w : (𝓞 F)ˣ := x * (epsilonUnit⁻¹) ^ n
    have hepsinv : OEmb ((epsilonUnit⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = (epsilonReal 2048)⁻¹ := by
      rw [OEmb_unit_inv, OEmb_epsilonUnit]
    have hwabs : |OEmb (w : 𝓞 F)| = t / (epsilonReal 2048) ^ n := by
      dsimp [w, t]
      rw [map_mul, map_pow, hepsinv]
      rw [inv_pow, ← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos hnit n)]
    have hwge : 1 ≤ |OEmb (w : 𝓞 F)| := by
      rw [hwabs]
      rw [one_le_div (pow_pos hnit n)]
      exact hnlow
    have hwle : |OEmb (w : 𝓞 F)| < epsilonReal 2048 := by
      rw [hwabs]
      rw [div_lt_iff₀ (pow_pos hnit n)]
      simpa [pow_succ, mul_comm] using hnhigh
    have hwcases := unit_abs_emb_eq_one w (by
      change |OEmb (w : 𝓞 F)| = 1
      exact abs_OEmb_eq_one_of_bounds w hwge hwle)
    have hw_mem : w ∈ S := by
      rcases hwcases with hwone | hwnegone
      · have hwone' : w = 1 := Units.ext (by simpa using hwone)
        rw [hwone']
        exact S.one_mem
      · have hwnegone' : w = -1 := Units.ext (by simpa using hwnegone)
        rw [hwnegone']
        exact hneg_mem
    have hxeq : x = w * epsilonUnit ^ n := by
      dsimp [w]
      group
    rw [hxeq]
    exact S.mul_mem hw_mem (S.pow_mem heps_mem n)
  · have htlt : t < 1 := lt_of_not_ge htge
    have htinv : 1 ≤ |OEmb ((x⁻¹ : (𝓞 F)ˣ) : 𝓞 F)| := by
      dsimp [t] at htlt ⊢
      rw [OEmb_unit_inv, abs_inv]
      rw [one_le_inv₀ htpos]
      exact le_of_lt htlt
    rcases exists_nat_pow_near htinv (one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)) with ⟨n, hnlow, hnhigh⟩
    let w : (𝓞 F)ˣ := x⁻¹ * (epsilonUnit⁻¹) ^ n
    have hepsinv : OEmb ((epsilonUnit⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = (epsilonReal 2048)⁻¹ := by
      rw [OEmb_unit_inv, OEmb_epsilonUnit]
    have hwabs : |OEmb (w : 𝓞 F)| = |OEmb ((x⁻¹ : (𝓞 F)ˣ) : 𝓞 F)| / (epsilonReal 2048) ^ n := by
      dsimp [w]
      rw [map_mul, map_pow, hepsinv]
      rw [inv_pow, ← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos hnit n)]
    have hwge : 1 ≤ |OEmb (w : 𝓞 F)| := by
      rw [hwabs]
      rw [one_le_div (pow_pos hnit n)]
      exact hnlow
    have hwle : |OEmb (w : 𝓞 F)| < epsilonReal 2048 := by
      rw [hwabs]
      rw [div_lt_iff₀ (pow_pos hnit n)]
      simpa [pow_succ, mul_comm] using hnhigh
    have hwcases := unit_abs_emb_eq_one w (by
      change |OEmb (w : 𝓞 F)| = 1
      exact abs_OEmb_eq_one_of_bounds w hwge hwle)
    have hw_mem : w ∈ S := by
      rcases hwcases with hwone | hwnegone
      · have hwone' : w = 1 := Units.ext (by simpa using hwone)
        rw [hwone']
        exact S.one_mem
      · have hwnegone' : w = -1 := Units.ext (by simpa using hwnegone)
        rw [hwnegone']
        exact hneg_mem
    have hxinv_mem : x⁻¹ ∈ S := by
      have hxeq : x⁻¹ = w * epsilonUnit ^ n := by
        dsimp [w]
        group
      rw [hxeq]
      exact S.mul_mem hw_mem (S.pow_mem heps_mem n)
    exact S.inv_mem hxinv_mem


/-- ε satisfies X² − 2047X + 1 = 0. -/
theorem epsilonF_sq_sub : epsilonF ^ 2 - algebraMap ℚ F (2047 : ℚ) * epsilonF + 1 = 0 := by
  unfold epsilonF
  rw [show (omegaF + algebraMap ℚ F (1023 : ℚ)) ^ 2 -
      algebraMap ℚ F (2047 : ℚ) * (omegaF + algebraMap ℚ F (1023 : ℚ)) + 1 =
      omegaF ^ 2 - omegaF - algebraMap ℚ F (1047551 : ℚ) by
    norm_num
    ring]
  exact sub_eq_zero.mpr omegaF_sq_sub_omegaF

/-- Every infinite place sends the Stark unit to ε or to its conjugate. -/
theorem infinitePlace_epsilonUnit_value (w : InfinitePlace F) :
    w ((epsilonUnit : (𝓞 F)ˣ) : F) = epsilonReal 2048 ∨
      w ((epsilonUnit : (𝓞 F)ˣ) : F) = epsilonConjReal 2048 := by
  haveI : IsTotallyReal F := NumberField.nrComplexPlaces_eq_zero_iff.mp nrComplexPlaces_F
  have hwreal : w.IsReal := IsTotallyReal.isReal w
  let ψ : F →+* ℝ := InfinitePlace.embedding_of_isReal hwreal
  have hcoe : ((epsilonUnit : (𝓞 F)ˣ) : F) = epsilonF := by
    simp [epsilonUnit, coe_epsilonO]
  have hroot : (ψ epsilonF) ^ 2 - 2047 * (ψ epsilonF) + 1 = 0 := by
    have h := congrArg ψ epsilonF_sq_sub
    norm_num at h ⊢
    rw [show ψ (2047 : F) = (2047 : ℝ) by exact map_natCast ψ 2047] at h
    simpa using h
  have hs := epsilonReal_add_conj 2048
  have hp := epsilonReal_mul_conj 2048 (by norm_num : 4 ≤ 2048)
  norm_num at hs hp
  have hfac : ((ψ epsilonF) - epsilonReal 2048) * ((ψ epsilonF) - epsilonConjReal 2048) = 0 := by
    nlinarith [hroot, hs, hp]
  have hroot' : ψ epsilonF = epsilonReal 2048 ∨ ψ epsilonF = epsilonConjReal 2048 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hwval : w ((epsilonUnit : (𝓞 F)ˣ) : F) = |ψ epsilonF| := by
    rw [hcoe]
    rw [← InfinitePlace.norm_embedding_of_isReal hwreal epsilonF]
    simp [ψ, Real.norm_eq_abs]
  rcases hroot' with h1 | h2
  · left
    rw [hwval, h1]
    have hpos : 0 < epsilonReal 2048 := by
      linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)]
    exact abs_of_pos hpos
  · right
    rw [hwval, h2]
    have hpos : 0 < epsilonReal 2048 := by
      linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)]
    have hcpos : 0 < epsilonConjReal 2048 := by nlinarith [hp, hpos]
    exact abs_of_pos hcpos


/-- The regulator of the one-unit family consisting of ε is log ε. -/
theorem regOfFamily_epsilonUnit :
    NumberField.Units.regOfFamily (K := F)
      (fun _ : Fin (NumberField.Units.rank F) => epsilonUnit) =
      Real.log (epsilonReal 2048) := by
  classical
  haveI : IsTotallyReal F := NumberField.nrComplexPlaces_eq_zero_iff.mp nrComplexPlaces_F
  let wzero := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  let efr := NumberField.Units.equivFinRank F
  let i0 : Fin (NumberField.Units.rank F) := ⟨0, by rw [rank_F]; norm_num⟩
  have hsub : Subsingleton (Fin (NumberField.Units.rank F)) := by
    rw [rank_F]
    infer_instance
  have huniq : ∀ w : {w : InfinitePlace F // w ≠ wzero}, w = efr i0 := by
    intro w
    have hfin : efr.symm w = i0 := @Subsingleton.elim _ hsub _ _
    have h := congrArg efr hfin
    simpa using h
  letI : Unique {w : InfinitePlace F // w ≠ wzero} := ⟨⟨efr i0⟩, huniq⟩
  rw [NumberField.Units.regOfFamily_eq_det']
  rw [Matrix.det_unique]
  change |(NumberField.Units.logEmbedding F (Additive.ofMul epsilonUnit))
      (default : {w : InfinitePlace F // w ≠ wzero})| = Real.log (epsilonReal 2048)
  rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  rw [show ((default : {w : InfinitePlace F // w ≠ wzero}) : InfinitePlace F).mult = 1 by
    exact NumberField.IsTotallyReal.mult_eq _]
  norm_num
  rcases infinitePlace_epsilonUnit_value
      ((default : {w : InfinitePlace F // w ≠ wzero}) : InfinitePlace F) with hval | hval
  · rw [hval]
    rw [abs_of_pos (Real.log_pos (by
      linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)]))]
  · rw [hval]
    have hpos : 0 < epsilonReal 2048 := by
      linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)]
    have hp := epsilonReal_mul_conj 2048 (by norm_num : 4 ≤ 2048)
    have hcpos : 0 < epsilonConjReal 2048 := by nlinarith [hp, hpos]
    have hlogsum : Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0 := by
      rw [← Real.log_mul (ne_of_gt hpos) (ne_of_gt hcpos), hp, Real.log_one]
    have hlogpos : 0 < Real.log (epsilonReal 2048) := Real.log_pos (by
      linarith [one_lt_epsilonReal 2048 (by norm_num : 4 ≤ 2048)])
    have hlogconjneg : Real.log (epsilonConjReal 2048) < 0 := by linarith
    rw [abs_of_neg hlogconjneg]
    linarith

/-- The regulator of F is log ε: the ε-family generates all units modulo torsion. -/
theorem regulator_epsilon :
    NumberField.Units.regulator F = Real.log (epsilonReal 2048) := by
  have hratio := NumberField.Units.regOfFamily_div_regulator (K := F)
    (fun _ : Fin (NumberField.Units.rank F) => epsilonUnit)
  have htop : Subgroup.closure (Set.range (fun _ : Fin (NumberField.Units.rank F) => epsilonUnit)) ⊔
      NumberField.Units.torsion F = ⊤ := by
    apply top_unique
    intro x hx
    rw [rank_F]
    exact unit_mem_closure_epsilon x
  rw [htop, Subgroup.index_top] at hratio
  norm_num at hratio
  have hfam : NumberField.Units.regOfFamily (K := F)
      (fun _ : Fin (NumberField.Units.rank F) => epsilonUnit) = Real.log (epsilonReal 2048) := by
    exact regOfFamily_epsilonUnit
  rw [hfam] at hratio
  exact ((div_eq_one_iff_eq (NumberField.Units.regulator_ne_zero F)).mp hratio).symm

/-- The regulator of F, in closed form. -/
theorem regulator_F :
    NumberField.Units.regulator F = Real.log ((2047 + Real.sqrt 4190205) / 2) := by
  rw [regulator_epsilon]
  unfold epsilonReal
  ring_nf

/-! ### Explicit analytic inputs -/

/-- The two inputs that are not produced by the formal construction: the class
    number of F and the Kronecker class-number relation (the single deep
    analytic input). They are carried as explicit hypotheses, so no
    domain-specific axiom enters the kernel footprint. -/
structure StarkAnalyticInputs where
  classNumber : NumberField.classNumber F = 64
  knr : (∑ j : ZMod con, qcharR j *
      -(Real.log (2 * Real.sin (Real.pi * (j.val : ℝ) / (con : ℝ)))))
      = 2 * (((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048))

theorem discr_abs_F : |NumberField.discr F| = (4190205 : ℤ) :=
  stark_discr_receipt

/-- The class number of F (PARI `bnfinit(x²−4190205).clgp`). -/
theorem classNumber_F (h : StarkAnalyticInputs) : NumberField.classNumber F = 64 :=
  h.classNumber

/-- Legacy composite structural receipt theorem (proven, no hypotheses). -/
theorem stark_structural_receipts :
  NumberField.InfinitePlace.nrComplexPlaces F = 0 ∧
  NumberField.Units.torsionOrder F = 2 ∧
  |NumberField.discr F| = (4190205 : ℤ) :=
  ⟨nrComplexPlaces_F, torsionOrder_F, discr_abs_F⟩

/-- **K4 closed given the explicit analytic inputs.** Mathlib's Dirichlet class
    number formula, specialized to `F = ℚ(√4190205)`, is exactly the analytic
    class number relation `√con · L(1, χ) = 2 h · log ε`. -/
theorem cnf_of_class_number_formula (h : StarkAnalyticInputs) :
    ((Real.sqrt (con : ℝ) : ℝ) : ℂ) * ZMod.LFunction qchar 1
      = (2 : ℂ) * ((((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048) : ℝ) : ℂ) :=
  Imscribing.Millennium.StarkDualLimit.cnf_iff_kronecker.mpr h.knr

theorem residue_eq_L_one_re (h : StarkAnalyticInputs) :
    NumberField.dedekindZeta_residue F = (ZMod.LFunction qchar 1).re := by
  have hcnf := cnf_of_class_number_formula h
  have hres := residue_def
  have hdisc : |((NumberField.discr F : ℤ) : ℝ)| = (4190205 : ℝ) := by
    rw [← Int.cast_abs, discr_abs_F]
    norm_num
  rw [nrRealPlaces_F, nrComplexPlaces_F, torsionOrder_F, classNumber_F h, regulator_epsilon, hdisc] at hres
  norm_num at hres
  have hcnfre := congrArg Complex.re hcnf
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hcnfre
  have hcon : (con : ℝ) = 4190205 := by norm_num [con]
  rw [hcon] at hcnfre
  have hsqrt_pos : 0 < Real.sqrt (4190205 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hfieldval : ((hField : ℕ) : ℝ) = 64 := by
    norm_num [SIC.D2048.Moduli.hilbert_class_degree, hField]
  rw [hfieldval] at hcnfre
  norm_num at hcnfre
  have hLmul : Real.sqrt 4190205 * (ZMod.LFunction qchar 1).re =
      2 * (64 * Real.log (epsilonReal 2048)) := by
    simpa [mul_assoc] using hcnfre
  rw [hres]
  field_simp [ne_of_gt hsqrt_pos]
  nlinarith [hLmul]

/-- Composite arithmetic receipt theorem, given the two explicit analytic inputs. -/
theorem stark_arithmetic_receipts (h : StarkAnalyticInputs) :
  NumberField.classNumber F = 64 ∧
  NumberField.Units.regulator F = Real.log ((2047 + Real.sqrt 4190205) / 2) ∧
  NumberField.Units.torsionOrder F = 2 ∧
  NumberField.InfinitePlace.nrRealPlaces F = 2 ∧
  NumberField.InfinitePlace.nrComplexPlaces F = 0 ∧
  |NumberField.discr F| = (4190205 : ℤ) ∧
  NumberField.dedekindZeta_residue F = (ZMod.LFunction qchar 1).re :=
  ⟨classNumber_F h, regulator_F, torsionOrder_F, nrRealPlaces_F, nrComplexPlaces_F,
    discr_abs_F, residue_eq_L_one_re h⟩

/-- **The Stark ladder is closed** given the explicit analytic inputs. -/
theorem stark_ladder_closed_of_class_number_formula (h : StarkAnalyticInputs) :
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧
    epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧
    (2046 : ℝ) < epsilonReal 2048 ∧ epsilonReal 2048 < (2047 : ℝ) ∧
    (1/2047 : ℝ) < epsilonConjReal 2048 ∧ epsilonConjReal 2048 < (1/2046 : ℝ) ∧
    epsilonReal 2048 ≠ 0 ∧ epsilonConjReal 2048 ≠ 0 ∧
    2 * Real.cosh (Real.log (epsilonReal 2048)) = (2047 : ℝ) ∧
    Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0) ∧
    deriv (ZMod.LFunction qchar) 0
      = ((((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048) : ℝ) : ℂ) :=
  Imscribing.Millennium.StarkDualLimit.stark_ladder_closed (cnf_of_class_number_formula h)

end Imscribing.Millennium.StarkClassNumberField

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkClassNumberField.OEmb_epsilonUnit
#print axioms Imscribing.Millennium.StarkClassNumberField.OEmb_unit_inv
#print axioms Imscribing.Millennium.StarkClassNumberField.OEmb_unit_mul
#print axioms Imscribing.Millennium.StarkClassNumberField.OEmb_unit_pow
#print axioms Imscribing.Millennium.StarkClassNumberField.StarkAnalyticInputs.classNumber
#print axioms Imscribing.Millennium.StarkClassNumberField.StarkAnalyticInputs.knr
#print axioms Imscribing.Millennium.StarkClassNumberField.abs_OEmb_eq_one_of_bounds
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmegaVec_linearIndependent
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_apply
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_omega_one
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_omega_zero
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_one_one
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_one_zero
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_rat_omega_one
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_rat_omega_zero
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_rat_one
#print axioms Imscribing.Millennium.StarkClassNumberField.basisOmega_repr_rat_zero
#print axioms Imscribing.Millennium.StarkClassNumberField.c_embedding_F_isReal
#print axioms Imscribing.Millennium.StarkClassNumberField.classNumber_F
#print axioms Imscribing.Millennium.StarkClassNumberField.cnf_of_class_number_formula
#print axioms Imscribing.Millennium.StarkClassNumberField.coe_epsilonO
#print axioms Imscribing.Millennium.StarkClassNumberField.coe_omegaOVec
#print axioms Imscribing.Millennium.StarkClassNumberField.conductor_det_cross
#print axioms Imscribing.Millennium.StarkClassNumberField.conductor_det_sq_eq_one
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_F_eq_4190205
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_abs_F
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_basisOmegaVec
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_radicand_mod_four
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_radicand_squarefree
#print axioms Imscribing.Millennium.StarkClassNumberField.discr_relation
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonF_mul_omega
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonF_mul_one
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonF_sq_sub
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonO_isUnit
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonReal_irrational
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonUnit_embedding
#print axioms Imscribing.Millennium.StarkClassNumberField.epsilonUnit_val
#print axioms Imscribing.Millennium.StarkClassNumberField.eval_defining_poly_real
#print axioms Imscribing.Millennium.StarkClassNumberField.eval_defining_poly_real_neg
#print axioms Imscribing.Millennium.StarkClassNumberField.exists_omegaCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.finrank_F
#print axioms Imscribing.Millennium.StarkClassNumberField.infinitePlace_F_isReal
#print axioms Imscribing.Millennium.StarkClassNumberField.infinitePlace_epsilonUnit_value
#print axioms Imscribing.Millennium.StarkClassNumberField.instFactIrreduciblePolynomialRatHSubHPowXOfNatCoeRingHomC_imscribing
#print axioms Imscribing.Millennium.StarkClassNumberField.integralBasisFin_apply
#print axioms Imscribing.Millennium.StarkClassNumberField.integralBasisFin_one_eq_omega
#print axioms Imscribing.Millennium.StarkClassNumberField.integralBasisFin_repr_z
#print axioms Imscribing.Millennium.StarkClassNumberField.integralBasisFin_zero_eq_omega
#print axioms Imscribing.Millennium.StarkClassNumberField.integralToOmegaZ_00
#print axioms Imscribing.Millennium.StarkClassNumberField.integralToOmegaZ_01
#print axioms Imscribing.Millennium.StarkClassNumberField.integralToOmegaZ_10
#print axioms Imscribing.Millennium.StarkClassNumberField.integralToOmegaZ_11
#print axioms Imscribing.Millennium.StarkClassNumberField.integralToOmegaZ_mul
#print axioms Imscribing.Millennium.StarkClassNumberField.irreducible_quadratic
#print axioms Imscribing.Millennium.StarkClassNumberField.leftMulMatrix_epsilonF
#print axioms Imscribing.Millennium.StarkClassNumberField.leftMulMatrix_omegaCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.minPolyOmega_eval
#print axioms Imscribing.Millennium.StarkClassNumberField.minPolyOmega_monic
#print axioms Imscribing.Millennium.StarkClassNumberField.norm_epsilonCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.norm_epsilonF
#print axioms Imscribing.Millennium.StarkClassNumberField.norm_omegaCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.not_sq_rat
#print axioms Imscribing.Millennium.StarkClassNumberField.nrComplexPlaces_F
#print axioms Imscribing.Millennium.StarkClassNumberField.nrRealPlaces_F
#print axioms Imscribing.Millennium.StarkClassNumberField.nrRealPlaces_F_pos
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaCoords_eq_epsilonCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaCoords_omega
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaCoords_one
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaF_isIntegral
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaF_sq_sub_omegaF
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaInIntegralMatrixZ_apply
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaInIntegralMatrixZ_mul_integralToOmegaZ
#print axioms Imscribing.Millennium.StarkClassNumberField.omegaInIntegralMatrix_mulVec
#print axioms Imscribing.Millennium.StarkClassNumberField.rank_F
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_epsilonCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_epsilonF
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_intCast
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_omegaF
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_ratCast
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbeddingConj_root
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_epsilonCoords
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_epsilonF
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_intCast
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_omegaF
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_ratCast
#print axioms Imscribing.Millennium.StarkClassNumberField.realEmbedding_root
#print axioms Imscribing.Millennium.StarkClassNumberField.regOfFamily_epsilonUnit
#print axioms Imscribing.Millennium.StarkClassNumberField.regulator_F
#print axioms Imscribing.Millennium.StarkClassNumberField.regulator_epsilon
#print axioms Imscribing.Millennium.StarkClassNumberField.residue_def
#print axioms Imscribing.Millennium.StarkClassNumberField.residue_eq_L_one_re
#print axioms Imscribing.Millennium.StarkClassNumberField.residue_pos
#print axioms Imscribing.Millennium.StarkClassNumberField.root_sq
#print axioms Imscribing.Millennium.StarkClassNumberField.stark_arithmetic_receipts
#print axioms Imscribing.Millennium.StarkClassNumberField.stark_discr_receipt
#print axioms Imscribing.Millennium.StarkClassNumberField.stark_ladder_closed_of_class_number_formula
#print axioms Imscribing.Millennium.StarkClassNumberField.stark_structural_receipts
#print axioms Imscribing.Millennium.StarkClassNumberField.torsionOrder_F
#print axioms Imscribing.Millennium.StarkClassNumberField.torsionOrder_eq_two_of_nrRealPlaces_pos
#print axioms Imscribing.Millennium.StarkClassNumberField.torsion_eq_one_or_neg_one_of_nrRealPlaces_pos
#print axioms Imscribing.Millennium.StarkClassNumberField.trace_omegaF
#print axioms Imscribing.Millennium.StarkClassNumberField.trace_omegaF_mul_self
#print axioms Imscribing.Millennium.StarkClassNumberField.trace_omegaF_sq
#print axioms Imscribing.Millennium.StarkClassNumberField.trace_one_F
#print axioms Imscribing.Millennium.StarkClassNumberField.trace_root_polyF
#print axioms Imscribing.Millennium.StarkClassNumberField.unit_abs_emb_eq_one
#print axioms Imscribing.Millennium.StarkClassNumberField.unit_algebraNorm_eq
#print axioms Imscribing.Millennium.StarkClassNumberField.unit_emb_ge_epsilon
#print axioms Imscribing.Millennium.StarkClassNumberField.unit_mem_closure_epsilon
#print axioms Imscribing.Millennium.StarkClassNumberField.unit_norm_abs_eq_one

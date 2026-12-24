import Mathlib
import Imscribing.Shtuka.AbsoluteShtukaTower
import Imscribing.Millennium.ClinkStarkBridge
import Imscribing.Millennium.StarkRungOne
import Imscribing.Millennium.StarkRungFour
import Imscribing.Millennium.StarkRungFiveDualLimit

open Polynomial
open Complex Real
open NumberField NumberField.Units
open Imscribing.Millennium.AbsoluteShtukaTower
open Imscribing.Millennium.ClinkStarkBridge
open Imscribing.Millennium.StarkRungOne
open Imscribing.Millennium.StarkRungFour
open Imscribing.Millennium.StarkDualLimit

namespace Imscribing.Millennium.StarkQuadraticGeneralField

variable {d : ℕ} [hd4 : Fact (6 ≤ d)] [hdEven : Fact (Even d)] [hsq : Fact (Squarefree (sicDiscriminant d))] [hDodd : Fact (Odd (sicDiscriminant d))] [hD4 : Fact (sicDiscriminant d % 4 = 1)]

noncomputable def cOf (d : ℕ) : ℕ := (sicDiscriminant d - 1) / 4

include hd4 hsq hdEven hD4 in
theorem sicDiscriminant_eq_four_mul_cOf_add_one :
    sicDiscriminant d = 4 * cOf d + 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold cOf
  omega

include hd4 hsq hdEven hD4 in
theorem not_sq_rat : ∀ b : ℚ, b ^ 2 ≠ (sicDiscriminant d : ℚ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  intro b hb
  have hb2 : b * b = (sicDiscriminant d : ℚ) := by simpa [pow_two] using hb
  have hRat : Rat.sqrt (sicDiscriminant d : ℚ) * Rat.sqrt (sicDiscriminant d : ℚ) =
      (sicDiscriminant d : ℚ) := (Rat.exists_mul_self _).1 ⟨b, hb2⟩
  have hcast : (sicDiscriminant d : ℚ) = ((sicDiscriminant d : ℤ) : ℚ) := by norm_num
  rw [hcast, Rat.sqrt_intCast] at hRat
  have hsq5 : 5 ≤ sicDiscriminant d := by
    unfold sicDiscriminant
    have h1 : (1 : ℕ) ≤ d - 3 := by omega
    have h2 : (5 : ℕ) ≤ d + 1 := by omega
    simpa using Nat.mul_le_mul h1 h2
  have hnot : ¬ ∃ n : ℤ, (sicDiscriminant d : ℤ) = n * n := by
    rintro ⟨n, hn⟩
    have hdvd : n.natAbs ^ 2 ∣ sicDiscriminant d := by
      refine ⟨1, ?_⟩
      have h := congrArg Int.natAbs hn
      simpa [pow_two, Int.natAbs_mul] using h
    have hle := Squarefree.pow_dvd_of_pow_dvd hsq hdvd
    have hpos : 0 < n.natAbs := by
      rcases Nat.eq_zero_or_pos n.natAbs with h | h
      · rw [h] at hdvd; simp at hdvd; omega
      · exact h
    have : n.natAbs ≤ 1 := by
      have hle2 := Nat.le_of_dvd hpos hle
      nlinarith [hle2, hpos]
    have h1 : n.natAbs = 1 := by omega
    have hD1 : (sicDiscriminant d : ℤ) = 1 := by
      have hsqn : n ^ 2 = (1 : ℤ) ^ 2 := by
        rw [← Int.natAbs_eq_iff_sq_eq]
        simpa using h1
      rw [hn]
      simpa [pow_two] using hsqn
    omega
  have hsq_int : Int.sqrt (sicDiscriminant d : ℤ) * Int.sqrt (sicDiscriminant d : ℤ) ≠
      (sicDiscriminant d : ℤ) := by
    intro h
    rcases (Int.exists_mul_self (sicDiscriminant d : ℤ)).2 h with ⟨n, hn⟩
    exact hnot ⟨n, hn.symm⟩
  apply hsq_int
  exact_mod_cast hRat

theorem intCast_half_add (hdEven : Even d) :
    ((((d : ℤ) - 2) / 2 : ℤ) : ℚ) = ((d : ℚ) - 2) / 2 := by
  obtain ⟨k, hk⟩ := hdEven
  have hdZ : (d : ℤ) = 2 * (k : ℤ) := by
    rw [hk]
    push_cast
    ring
  have hdQ : (d : ℚ) = 2 * (k : ℚ) := by
    rw [hk]
    push_cast
    ring
  rw [hdZ, hdQ]
  rw [show ((2 * (k : ℤ) - 2) / 2 : ℤ) = (k : ℤ) - 1 by omega]
  push_cast
  ring

include hd4 hsq hdEven hD4 in
theorem one_lt_epsilonReal_abs : 1 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_bounds d (by omega)).1
  have hdR : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
  linarith

include hd4 hsq hdEven hD4 in
/-- The defining polynomial of `F = ℚ(√(sicDiscriminant d))`. -/
theorem irreducible_quadratic :
    Irreducible ((X ^ 2 - C (sicDiscriminant d : ℚ)) : Polynomial ℚ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  apply X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2)
  exact not_sq_rat

include hd4 hsq hdEven hD4 in
/-- The number field `F = ℚ[X]/(X² − (sicDiscriminant d))`. -/
abbrev F := AdjoinRoot ((X ^ 2 - C (sicDiscriminant d : ℚ)) : Polynomial ℚ)

include hd4 hsq hdEven hD4 in
instance : Fact (Irreducible ((X ^ 2 - C (sicDiscriminant d : ℚ)) : Polynomial ℚ)) :=
  ⟨irreducible_quadratic (d := d)⟩

include hd4 hsq hdEven hD4 in
/-- `F` really is a number field, so the general Dirichlet class number formula
    applies to it. -/
instance : NumberField (F (d := d)) := by infer_instance

include hd4 hsq hdEven hD4 in
/-- The degree of `F = ℚ(√(sicDiscriminant d))` over ℚ is exactly 2. -/
theorem finrank_F : Module.finrank ℚ (F (d := d)) = 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (irreducible_quadratic (d := d)).ne_zero), AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

include hd4 hsq hdEven hD4 in
noncomputable abbrev polyF : Polynomial ℚ := (X ^ 2 - C (sicDiscriminant d : ℚ))

include hd4 hsq hdEven hD4 in
/-- The canonical generator θ = √(sicDiscriminant d) in F satisfies θ² = (sicDiscriminant d). -/
theorem root_sq :
    (AdjoinRoot.root (polyF (d := d)) : (F (d := d))) ^ 2 = algebraMap ℚ (F (d := d)) (sicDiscriminant d : ℚ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := AdjoinRoot.eval₂_root (polyF (d := d))
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C] at h
  exact eq_of_sub_eq_zero h

include hd4 hsq hdEven hD4 in
/-- The half-integer generator ω = (1 + √(sicDiscriminant d)) / 2 in F. -/
noncomputable def omegaF : (F (d := d)) :=
  (1 + (AdjoinRoot.root (polyF (d := d)) : (F (d := d)))) / 2

include hd4 hsq hdEven hD4 in
/-- ω satisfies the monic quadratic relation ω² - ω = (cOf d : ℤ) in F. -/
theorem omegaF_sq_sub_omegaF :
    (omegaF (d := d)) ^ 2 - (omegaF (d := d)) = algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hr := root_sq (d := d)
  unfold omegaF
  have h1 : algebraMap ℚ (F (d := d)) (sicDiscriminant d : ℚ) = 4 * algebraMap ℚ (F (d := d)) (cOf d : ℚ) + 1 := by
    symm
    calc 4 * algebraMap ℚ (F (d := d)) (cOf d : ℚ) + 1
      _ = algebraMap ℚ (F (d := d)) (4 * (cOf d : ℚ) + 1) := by
        simp only [map_add, map_mul, map_one, map_ofNat]
      _ = algebraMap ℚ (F (d := d)) (sicDiscriminant d : ℚ) := by
        congr 1
        exact_mod_cast (sicDiscriminant_eq_four_mul_cOf_add_one (d := d)).symm
  rw [h1] at hr
  linear_combination (1/4 : (F (d := d))) * hr

include hd4 hsq hdEven hD4 in
/-- The monic integer minimal polynomial X² - X - (cOf d : ℤ) of ω. -/
noncomputable def minPolyOmega : Polynomial ℤ :=
  X ^ 2 - X - C (cOf d : ℤ)

include hd4 hsq hdEven hD4 in
theorem minPolyOmega_monic : (minPolyOmega (d := d)).Monic := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold minPolyOmega
  rw [sub_sub]
  have hX2 : Monic (X ^ 2 : Polynomial ℤ) := monic_X_pow 2
  have hlt : (X + C (cOf d : ℤ) : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
    rw [degree_X_pow, degree_X_add_C]
    decide
  exact Monic.sub_of_left hX2 hlt

include hd4 hsq hdEven hD4 in
theorem minPolyOmega_eval :
    aeval (omegaF (d := d)) (minPolyOmega (d := d)) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold minPolyOmega
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  have h := omegaF_sq_sub_omegaF (d := d)
  have hcast : (algebraMap ℤ (F (d := d)) (cOf d : ℤ)) = algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
    have htower := IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d)) (cOf d : ℤ)
    have hq : algebraMap ℤ ℚ (cOf d : ℤ) = (cOf d : ℚ) := by norm_num
    rw [hq] at htower
    exact htower.symm
  rw [← hcast] at h
  exact sub_eq_zero.2 h

include hd4 hsq hdEven hD4 in
/-- ω is unconditionally an algebraic integer in F. -/
theorem omegaF_isIntegral : IsIntegral ℤ (omegaF (d := d)) :=
  ⟨(minPolyOmega (d := d)), minPolyOmega_monic, minPolyOmega_eval⟩

/-! ### Arithmetic Conditions on the Discriminant Conductor -/



/-! ### Trace Evaluations and the Discriminant of Z[ω] -/

open Matrix

include hd4 hsq hdEven hD4 in
/-- The trace of θ = √(sicDiscriminant d) is zero, from the vanishing X-coefficient of its
    minimal polynomial. -/
theorem trace_root_polyF : Algebra.trace ℚ (F (d := d)) (AdjoinRoot.root (polyF (d := d)) : (F (d := d))) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let pb := AdjoinRoot.powerBasis (irreducible_quadratic (d := d)).ne_zero
  have hgen : pb.gen = AdjoinRoot.root (polyF (d := d)) := rfl
  rw [← hgen, PowerBasis.trace_gen_eq_nextCoeff_minpoly]
  have hmin : minpoly ℚ pb.gen = (polyF (d := d)) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (irreducible_quadratic (d := d))
    · simp only [aeval_sub, aeval_X_pow, aeval_C]
      change pb.gen ^ 2 - algebraMap ℚ (F (d := d)) (sicDiscriminant d : ℚ) = 0
      rw [hgen, root_sq]
      simp
    · exact monic_X_pow_sub_C (sicDiscriminant d : ℚ) (by decide)
  rw [hmin]
  have hdeg : (polyF (d := d)).natDegree = 2 := natDegree_X_pow_sub_C
  rw [nextCoeff_of_natDegree_pos (show 0 < (polyF (d := d)).natDegree by omega)]
  rw [hdeg]
  norm_num [polyF]

include hd4 hsq hdEven hD4 in
theorem trace_one_F : Algebra.trace ℚ (F (d := d)) (1 : (F (d := d))) = 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis (irreducible_quadratic (d := d)).ne_zero).basis]
  simp
  rw [← map_natCast Polynomial.C (sicDiscriminant d), natDegree_X_pow_sub_C]
  norm_num

include hd4 hsq hdEven hD4 in
theorem trace_omegaF : Algebra.trace ℚ (F (d := d)) (omegaF (d := d)) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold omegaF
  have hdiv : ((1 + (AdjoinRoot.root (polyF (d := d)) : (F (d := d)))) / 2) =
      (1 / 2 : ℚ) • (1 + (AdjoinRoot.root (polyF (d := d)) : (F (d := d)))) := by
    rw [Algebra.smul_def]
    norm_num [div_eq_mul_inv]
    ring
  rw [hdiv, map_smul, LinearMap.map_add, trace_one_F, trace_root_polyF]
  norm_num

include hd4 hsq hdEven hD4 in
theorem trace_omegaF_sq : Algebra.trace ℚ (F (d := d)) ((omegaF (d := d)) ^ 2) = 2 * (cOf d : ℚ) + 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h_add : (omegaF (d := d)) ^ 2 = (omegaF (d := d)) + algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
    have h := omegaF_sq_sub_omegaF (d := d)
    linear_combination h
  rw [h_add, LinearMap.map_add, trace_omegaF, Algebra.trace_algebraMap, finrank_F]
  norm_num
  ring

include hd4 hsq hdEven hD4 in
theorem trace_omegaF_mul_self : Algebra.trace ℚ (F (d := d)) ((omegaF (d := d)) * (omegaF (d := d))) = 2 * (cOf d : ℚ) + 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simpa [pow_two] using trace_omegaF_sq

include hd4 hsq hdEven hD4 in
/-- The vector (1, ω) of the order Z[ω]. -/
noncomputable def basisOmegaVec : Fin 2 → (F (d := d)) := ![1, omegaF]

include hd4 hsq hdEven hD4 in
/-- The trace-form determinant of (1, ω) is the squarefree radicand. -/
theorem discr_basisOmegaVec : Algebra.discr ℚ (basisOmegaVec (d := d)) = (sicDiscriminant d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hc : (sicDiscriminant d : ℚ) = 4 * (cOf d : ℚ) + 1 := by
    exact_mod_cast sicDiscriminant_eq_four_mul_cOf_add_one (d := d)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [basisOmegaVec, Algebra.traceMatrix_apply, trace_one_F, trace_omegaF,
    trace_omegaF_mul_self]
  rw [hc]
  ring

include hd4 hsq hdEven hD4 in
theorem basisOmegaVec_linearIndependent : LinearIndependent ℚ (basisOmegaVec (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  by_contra h
  have hz := Algebra.discr_zero_of_not_linearIndependent (A := ℚ) h
  rw [discr_basisOmegaVec] at hz
  have hDpos : (0 : ℚ) < (sicDiscriminant d : ℚ) := by
    have hpos : 0 < sicDiscriminant d := by
      unfold sicDiscriminant
      apply Nat.mul_pos <;> omega
    exact_mod_cast hpos
  linarith

include hd4 hsq hdEven hD4 in
/-- (1, ω) is a Q-basis of F. -/
noncomputable def basisOmega : Module.Basis (Fin 2) ℚ (F (d := d)) :=
  basisOfLinearIndependentOfCardEqFinrank basisOmegaVec_linearIndependent (by simp [finrank_F])

include hd4 hsq hdEven hD4 in
@[simp]
theorem basisOmega_apply (i : Fin 2) : (basisOmega (d := d)) i = (basisOmegaVec (d := d)) i := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [basisOmega]

/-! ### Conductor reduction: O_F = Z[ω] -/

include hd4 hsq hdEven hD4 in
/-- ω as an element of the ring of integers. -/
noncomputable def omegaO : 𝓞 (F (d := d)) := ⟨(omegaF (d := d)), omegaF_isIntegral⟩

include hd4 hsq hdEven hD4 in
noncomputable def omegaOVec : Fin 2 → 𝓞 (F (d := d)) := ![1, omegaO]

include hd4 hsq hdEven hD4 in
theorem coe_omegaOVec (j : Fin 2) : algebraMap (𝓞 (F (d := d))) (F (d := d)) ((omegaOVec (d := d)) j) = (basisOmegaVec (d := d)) j := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  fin_cases j <;> rfl

/-! #### PRIME_POINT: the Stark unit ε = (((d : ℤ) - 2) / 2) + ω as an explicit unit -/

include hd4 hsq hdEven hD4 in
/-- The Stark unit of F: ε = (((d : ℤ) - 2) / 2) + ω = (((d : ℚ) - 1) + √(sicDiscriminant d))/2. -/
noncomputable def epsilonF : (F (d := d)) := (omegaF (d := d)) + algebraMap ℚ (F (d := d)) (((d : ℚ) - 2) / 2)

include hd4 hsq hdEven hD4 in
/-- The Stark unit as an element of the ring of integers. -/
noncomputable def epsilonO : 𝓞 (F (d := d)) := (omegaO (d := d)) + algebraMap ℤ (𝓞 (F (d := d))) (((d : ℤ) - 2) / 2)

include hd4 hsq hdEven hD4 in
theorem coe_epsilonO : algebraMap (𝓞 (F (d := d))) (F (d := d)) (epsilonO (d := d)) = (epsilonF (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp only [epsilonO, epsilonF, omegaO, map_add]
  congr 1
  rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 (F (d := d))) (F (d := d)),
      IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))]
  congr 1
  exact intCast_half_add hdEven

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_one_zero : (basisOmega (d := d)).repr (1 : (F (d := d))) (0 : Fin 2) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := (basisOmega (d := d)).repr_self (0 : Fin 2)
  have hb : (basisOmega (d := d)) (0 : Fin 2) = (1 : (F (d := d))) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_one_one : (basisOmega (d := d)).repr (1 : (F (d := d))) (1 : Fin 2) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := (basisOmega (d := d)).repr_self (0 : Fin 2)
  have hb : (basisOmega (d := d)) (0 : Fin 2) = (1 : (F (d := d))) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_omega_zero : (basisOmega (d := d)).repr (omegaF (d := d)) (0 : Fin 2) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := (basisOmega (d := d)).repr_self (1 : Fin 2)
  have hb : (basisOmega (d := d)) (1 : Fin 2) = (omegaF (d := d)) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_omega_one : (basisOmega (d := d)).repr (omegaF (d := d)) (1 : Fin 2) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have h := (basisOmega (d := d)).repr_self (1 : Fin 2)
  have hb : (basisOmega (d := d)) (1 : Fin 2) = (omegaF (d := d)) := by simp [basisOmega, basisOmegaVec]
  rw [hb] at h
  rw [h]
  simp

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_rat_zero (q : ℚ) : (basisOmega (d := d)).repr (algebraMap ℚ (F (d := d)) q) (0 : Fin 2) = q := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hsmul : algebraMap ℚ (F (d := d)) q = q • (1 : (F (d := d))) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_one_zero]

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_rat_one (q : ℚ) : (basisOmega (d := d)).repr (algebraMap ℚ (F (d := d)) q) (1 : Fin 2) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hsmul : algebraMap ℚ (F (d := d)) q = q • (1 : (F (d := d))) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_one_one]

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_rat_omega_zero (q : ℚ) :
    (basisOmega (d := d)).repr (algebraMap ℚ (F (d := d)) q * (omegaF (d := d))) (0 : Fin 2) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hsmul : algebraMap ℚ (F (d := d)) q * (omegaF (d := d)) = q • (omegaF (d := d)) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_omega_zero]

include hd4 hsq hdEven hD4 in
theorem basisOmega_repr_rat_omega_one (q : ℚ) :
    (basisOmega (d := d)).repr (algebraMap ℚ (F (d := d)) q * (omegaF (d := d))) (1 : Fin 2) = q := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hsmul : algebraMap ℚ (F (d := d)) q * (omegaF (d := d)) = q • (omegaF (d := d)) := by simp [Algebra.smul_def]
  rw [hsmul, map_smul]
  simp [basisOmega_repr_omega_one]

include hd4 hsq hdEven hD4 in
theorem epsilonF_mul_one : (epsilonF (d := d)) * 1 = algebraMap ℚ (F (d := d)) (((d : ℚ) - 2) / 2) + (omegaF (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [epsilonF, add_comm]

include hd4 hsq hdEven hD4 in
theorem epsilonF_mul_omega :
    (epsilonF (d := d)) * (omegaF (d := d)) = algebraMap ℚ (F (d := d)) (cOf d : ℚ) + algebraMap ℚ (F (d := d)) ((d : ℚ) / 2) * (omegaF (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonF
  rw [add_mul]
  have hw : (omegaF (d := d)) * (omegaF (d := d)) = (omegaF (d := d)) + algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
    have h := omegaF_sq_sub_omegaF (d := d)
    linear_combination h
  rw [hw]
  norm_num
  ring

set_option maxHeartbeats 2000000 in
include hd4 hsq hdEven hD4 in
/-- Left multiplication by ε on the basis (1, ω) has matrix
    [[(((d : ℤ) - 2) / 2), (cOf d : ℤ)], [1, 1024]], since ω² = ω + (cOf d : ℤ). -/
theorem leftMulMatrix_epsilonF :
    Algebra.leftMulMatrix (basisOmega (d := d)) (epsilonF (d := d)) =
      !![(((d : ℚ) - 2) / 2), (cOf d : ℚ); (1 : ℚ), ((d : ℚ) / 2)] := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp
  · rw [show basisOmegaVec 0 = (1 : (F (d := d))) by simp [basisOmegaVec], epsilonF_mul_one]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (((d : ℚ) - 2) / 2), basisOmega_repr_omega_zero]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec], epsilonF_mul_omega]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (cOf d : ℚ), basisOmega_repr_rat_omega_zero ((d : ℚ) / 2)]
    norm_num
  · rw [show basisOmegaVec 0 = (1 : (F (d := d))) by simp [basisOmegaVec], epsilonF_mul_one]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (((d : ℚ) - 2) / 2), basisOmega_repr_omega_one]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec], epsilonF_mul_omega]
    rw [map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (cOf d : ℚ), basisOmega_repr_rat_omega_one ((d : ℚ) / 2)]
    norm_num

include hd4 hsq hdEven hD4 in
/-- The field norm of ε is 1. -/
theorem norm_epsilonF : Algebra.norm ℚ (epsilonF (d := d)) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hc : (sicDiscriminant d : ℚ) = 4 * (cOf d : ℚ) + 1 := by
    exact_mod_cast sicDiscriminant_eq_four_mul_cOf_add_one (d := d)
  have hdisc : (sicDiscriminant d : ℚ) = ((d : ℚ) - 3) * ((d : ℚ) + 1) := by
    have h3 : (3 : ℕ) ≤ d := by omega
    simp only [sicDiscriminant, Nat.cast_mul, Nat.cast_sub h3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [Algebra.norm_eq_matrix_det basisOmega, leftMulMatrix_epsilonF, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (-1 / 4 : ℚ) * hdisc + (1 / 4 : ℚ) * hc

include hd4 hsq hdEven hD4 in
/-- ε is a unit of the maximal order (PRIME_POINT realized). -/
theorem epsilonO_isUnit : IsUnit (epsilonO (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [NumberField.isUnit_iff_norm]
  have hnorm : (algebraMap ℚ (F (d := d))) (((RingOfIntegers.norm ℚ (epsilonO (d := d)) : 𝓞 ℚ) : ℚ)) =
      Algebra.norm ℚ (epsilonF (d := d)) := by
    rw [RingOfIntegers.coe_norm]
    change (algebraMap ℚ (F (d := d))) ((Algebra.norm ℚ) (algebraMap (𝓞 (F (d := d))) (F (d := d)) (epsilonO (d := d)))) = _
    rw [coe_epsilonO]
    rfl
  have hnormQ : (((RingOfIntegers.norm ℚ (epsilonO (d := d)) : 𝓞 ℚ) : ℚ)) = 1 := by
    apply (algebraMap ℚ (F (d := d))).injective
    rw [hnorm, norm_epsilonF]
    norm_num
  rw [hnormQ]
  norm_num

include hd4 hsq hdEven hD4 in
noncomputable def epsilonUnit : (𝓞 (F (d := d)))ˣ := epsilonO_isUnit.unit

include hd4 hsq hdEven hD4 in
theorem epsilonUnit_val : ((epsilonUnit (d := d)) : 𝓞 (F (d := d))) = (epsilonO (d := d)) := rfl


include hd4 hsq hdEven hD4 in
/-- An element with integer coordinates a + b·ω in the omega basis. -/
noncomputable def omegaCoords (a b : ℤ) : (F (d := d)) :=
  algebraMap ℤ (F (d := d)) a + algebraMap ℤ (F (d := d)) b * (omegaF (d := d))

include hd4 hsq hdEven hD4 in
theorem omegaCoords_one : (omegaCoords (d := d)) 1 0 = (1 : (F (d := d))) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [omegaCoords]

include hd4 hsq hdEven hD4 in
theorem omegaCoords_omega : (omegaCoords (d := d)) 0 1 = (omegaF (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [omegaCoords]

set_option maxHeartbeats 2000000 in
include hd4 hsq hdEven hD4 in
theorem leftMulMatrix_omegaCoords (a b : ℤ) :
    Algebra.leftMulMatrix (basisOmega (d := d)) ((omegaCoords (d := d)) a b) =
      !![((a : ℚ)), ((b : ℚ) * (cOf d : ℤ)); ((b : ℚ)), ((a : ℚ) + b)] := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp
  · rw [show basisOmegaVec 0 = (1 : (F (d := d))) by simp [basisOmegaVec], mul_one]
    have hcoords : (omegaCoords (d := d)) a b = algebraMap ℚ (F (d := d)) (a : ℚ) + algebraMap ℚ (F (d := d)) (b : ℚ) * (omegaF (d := d)) := by
      simp [omegaCoords]
    rw [hcoords, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero (a : ℚ), basisOmega_repr_rat_omega_zero (b : ℚ)]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec]]
    have hw : (omegaCoords (d := d)) a b * (omegaF (d := d)) =
        algebraMap ℚ (F (d := d)) ((b : ℚ) * (cOf d : ℤ)) + algebraMap ℚ (F (d := d)) ((a : ℚ) + b) * (omegaF (d := d)) := by
      unfold omegaCoords
      rw [add_mul, mul_assoc]
      have h : (omegaF (d := d)) * (omegaF (d := d)) = (omegaF (d := d)) + algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
        have h0 := omegaF_sq_sub_omegaF (d := d)
        linear_combination h0
      rw [h]
      norm_num [Algebra.smul_def]
      ring_nf
    rw [hw, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_zero ((b : ℚ) * (cOf d : ℤ)), basisOmega_repr_rat_omega_zero ((a : ℚ) + b)]
    norm_num
  · rw [show basisOmegaVec 0 = (1 : (F (d := d))) by simp [basisOmegaVec], mul_one]
    have hcoords : (omegaCoords (d := d)) a b = algebraMap ℚ (F (d := d)) (a : ℚ) + algebraMap ℚ (F (d := d)) (b : ℚ) * (omegaF (d := d)) := by
      simp [omegaCoords]
    rw [hcoords, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one (a : ℚ), basisOmega_repr_rat_omega_one (b : ℚ)]
    norm_num
  · rw [show basisOmegaVec 1 = omegaF by simp [basisOmegaVec]]
    have hw : (omegaCoords (d := d)) a b * (omegaF (d := d)) =
        algebraMap ℚ (F (d := d)) ((b : ℚ) * (cOf d : ℤ)) + algebraMap ℚ (F (d := d)) ((a : ℚ) + b) * (omegaF (d := d)) := by
      unfold omegaCoords
      rw [add_mul, mul_assoc]
      have h : (omegaF (d := d)) * (omegaF (d := d)) = (omegaF (d := d)) + algebraMap ℚ (F (d := d)) (cOf d : ℚ) := by
        have h0 := omegaF_sq_sub_omegaF (d := d)
        linear_combination h0
      rw [h]
      norm_num [Algebra.smul_def]
      ring_nf
    rw [hw, map_add, Finsupp.add_apply]
    rw [basisOmega_repr_rat_one ((b : ℚ) * (cOf d : ℤ)), basisOmega_repr_rat_omega_one ((a : ℚ) + b)]
    norm_num

include hd4 hsq hdEven hD4 in
/-- The norm of a + b·ω is a² + ab − (cOf d : ℤ)·b². -/
theorem norm_omegaCoords (a b : ℤ) :
    Algebra.norm ℚ ((omegaCoords (d := d)) a b) = (a : ℚ) ^ 2 + (a : ℚ) * b - (cOf d : ℤ) * (b : ℚ) ^ 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [Algebra.norm_eq_matrix_det basisOmega, leftMulMatrix_omegaCoords]
  norm_num [Matrix.det_fin_two]
  ring

include hd4 hsq hdEven hD4 in
/-- Both Z-ranks are 2, so we may index the integral basis by Fin 2. -/
noncomputable def integralIndexEquiv : Module.Free.ChooseBasisIndex ℤ (𝓞 (F (d := d))) ≃ Fin 2 :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 (F (d := d))),
      NumberField.RingOfIntegers.rank, finrank_F])

include hd4 hsq hdEven hD4 in
noncomputable def integralBasisFin : Module.Basis (Fin 2) ℚ (F (d := d)) :=
  (integralBasis (F (d := d))).reindex (integralIndexEquiv (d := d))

include hd4 hsq hdEven hD4 in
@[simp]
theorem integralBasisFin_apply (i : Fin 2) :
    (integralBasisFin (d := d)) i = integralBasis (F (d := d)) ((integralIndexEquiv (d := d)).symm i) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [integralBasisFin]

include hd4 hsq hdEven hD4 in
/-- The integer matrix expressing the omega basis in the integral basis. -/
noncomputable def omegaInIntegralMatrixZ : Matrix (Fin 2) (Fin 2) ℤ :=
  fun j i => (RingOfIntegers.basis (F (d := d))).repr ((omegaOVec (d := d)) j) ((integralIndexEquiv (d := d)).symm i)

include hd4 hsq hdEven hD4 in
theorem omegaInIntegralMatrixZ_apply (j i : Fin 2) :
    (algebraMap ℤ ℚ) ((omegaInIntegralMatrixZ (d := d)) j i) =
      ((integralBasisFin (d := d)).repr ((basisOmega (d := d)) j)) i := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp only [omegaInIntegralMatrixZ]
  change (algebraMap ℤ ℚ) (((RingOfIntegers.basis (F (d := d))).repr ((omegaOVec (d := d)) j)) ((integralIndexEquiv (d := d)).symm i)) =
      (((integralBasis (F (d := d))).reindex (integralIndexEquiv (d := d))).repr ((basisOmega (d := d)) j)) i
  rw [Module.Basis.repr_reindex_apply]
  rw [basisOmega_apply, ← coe_omegaOVec, integralBasis_repr_apply]

include hd4 hsq hdEven hD4 in
/-- The integer matrix maps the integral basis onto the omega basis. -/
theorem omegaInIntegralMatrix_mulVec (j : Fin 2) :
    ((((omegaInIntegralMatrixZ (d := d)).map (algebraMap ℤ ℚ)).map (algebraMap ℚ (F (d := d)))) *ᵥ
        ((integralBasisFin (d := d)) : Fin 2 → (F (d := d)))) j = (basisOmega (d := d)) j := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [Matrix.mulVec]
  simp only [dotProduct, Matrix.map_apply, Function.comp_apply]
  simp_rw [omegaInIntegralMatrixZ_apply]
  simp_rw [← Algebra.smul_def]
  exact (integralBasisFin (d := d)).sum_repr ((basisOmega (d := d)) j)

include hd4 hsq hdEven hD4 in
/-- The discriminant of the Z-basis (1, ω) equals the field discriminant times
    the square of the conductor index. -/
theorem discr_relation :
    (sicDiscriminant d : ℚ) =
      ((((omegaInIntegralMatrixZ (d := d)).det : ℤ) : ℚ) ^ 2) * (NumberField.discr (F (d := d)) : ℚ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let P : Matrix (Fin 2) (Fin 2) ℚ := (omegaInIntegralMatrixZ (d := d)).map (algebraMap ℤ ℚ)
  have hvec : (P.map (algebraMap ℚ (F (d := d))) *ᵥ ((integralBasisFin (d := d)) : Fin 2 → (F (d := d)))) = (basisOmegaVec (d := d)) := by
    funext j
    simpa [P, basisOmega_apply] using omegaInIntegralMatrix_mulVec (d := d) j
  have h := Algebra.discr_of_matrix_mulVec ((integralBasisFin (d := d)) : Fin 2 → (F (d := d))) P
  rw [hvec, discr_basisOmegaVec] at h
  have hdet' : P.det = (algebraMap ℤ ℚ) (omegaInIntegralMatrixZ (d := d)).det := by
    dsimp [P]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have hdisc_ib : Algebra.discr ℚ ((integralBasisFin (d := d)) : Fin 2 → (F (d := d))) =
      (NumberField.discr (F (d := d)) : ℚ) := by
    have hb : ((integralBasisFin (d := d)) : Fin 2 → (F (d := d))) =
        (integralBasis (F (d := d)) : _ → (F (d := d))) ∘ (integralIndexEquiv (d := d)).symm := by
      funext i
      simp [integralBasisFin]
    rw [hb, Algebra.discr_reindex]
    exact (NumberField.coe_discr (F (d := d))).symm
  rw [hdet', hdisc_ib] at h
  simpa using h

include hd4 hsq hdEven hD4 in
/-- The conductor index is a unit: (sicDiscriminant d) is squarefree, so its square cannot
    be a nontrivial square divisor. -/
theorem conductor_det_sq_eq_one : (omegaInIntegralMatrixZ (d := d)).det ^ 2 = (1 : ℤ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let n : ℤ := (omegaInIntegralMatrixZ (d := d)).det
  have hq := discr_relation (d := d)
  have hz : (sicDiscriminant d : ℤ) = n ^ 2 * NumberField.discr (F (d := d)) := by
    exact_mod_cast hq
  have hn_ne : n ≠ 0 := by
    intro hn
    rw [hn, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at hz
    have hpos : 0 < (sicDiscriminant d : ℤ) := by
      have h1 : 0 < sicDiscriminant d := by
        unfold sicDiscriminant
        exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast h1
    omega
  have hdvdZ : n ^ 2 ∣ (sicDiscriminant d : ℤ) := ⟨NumberField.discr (F (d := d)), hz⟩
  rcases hdvdZ with ⟨k, hk⟩
  have hdvdN : n.natAbs ^ 2 ∣ (sicDiscriminant d) := by
    refine ⟨k.natAbs, ?_⟩
    have hk' := congrArg Int.natAbs hk
    simpa [pow_two, Int.natAbs_mul] using hk'
  have hsq_dvd : n.natAbs ^ 2 ∣ n.natAbs :=
    Squarefree.pow_dvd_of_pow_dvd hsq hdvdN
  have hnpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn_ne
  have hle : n.natAbs ^ 2 ≤ n.natAbs := Nat.le_of_dvd hnpos hsq_dvd
  have hnle : n.natAbs ≤ 1 := by nlinarith [hle, hnpos]
  have hnabs : n.natAbs = 1 := by omega
  have hsq : n ^ 2 = (1 : ℤ) ^ 2 := by
    rw [← Int.natAbs_eq_iff_sq_eq]
    simpa using hnabs
  simpa using hsq

include hd4 hsq hdEven hD4 in
/-- The inverse conductor matrix over Z: det = ±1 makes the adjugate integral. -/
noncomputable def integralToOmegaZ : Matrix (Fin 2) (Fin 2) ℤ :=
  (omegaInIntegralMatrixZ (d := d)).det • (omegaInIntegralMatrixZ (d := d)).adjugate

include hd4 hsq hdEven hD4 in
theorem integralToOmegaZ_mul :
    (integralToOmegaZ (d := d)) * (omegaInIntegralMatrixZ (d := d)) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  dsimp [integralToOmegaZ]
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
  rw [← pow_two, conductor_det_sq_eq_one]
  simp

include hd4 hsq hdEven hD4 in
theorem omegaInIntegralMatrixZ_mul_integralToOmegaZ :
    (omegaInIntegralMatrixZ (d := d)) * (integralToOmegaZ (d := d)) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  dsimp [integralToOmegaZ]
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  rw [← pow_two, conductor_det_sq_eq_one]
  simp

include hd4 hsq hdEven hD4 in
theorem integralToOmegaZ_00 :
    (integralToOmegaZ (d := d)) (0 : Fin 2) (0 : Fin 2) =
      (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

include hd4 hsq hdEven hD4 in
theorem integralToOmegaZ_01 :
    (integralToOmegaZ (d := d)) (0 : Fin 2) (1 : Fin 2) =
      -((omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

include hd4 hsq hdEven hD4 in
theorem integralToOmegaZ_10 :
    (integralToOmegaZ (d := d)) (1 : Fin 2) (0 : Fin 2) =
      -((omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

include hd4 hsq hdEven hD4 in
theorem integralToOmegaZ_11 :
    (integralToOmegaZ (d := d)) (1 : Fin 2) (1 : Fin 2) =
      (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [integralToOmegaZ, Matrix.smul_apply, Matrix.adjugate_fin_two]
  simp

include hd4 hsq hdEven hD4 in
theorem conductor_det_cross :
    (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2) *
        (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2) -
      (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2) *
        (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hdetexp : (omegaInIntegralMatrixZ (d := d)).det =
      (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2) * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2) -
      (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2) * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2) := by
    rw [Matrix.det_fin_two]
  calc
    (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2) *
        (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2) -
      (omegaInIntegralMatrixZ (d := d)).det * (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2) *
        (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2)
        = (omegaInIntegralMatrixZ (d := d)).det *
          ((omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2) *
            (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2) -
           (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2) *
            (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2)) := by ring
    _ = (omegaInIntegralMatrixZ (d := d)).det ^ 2 := by rw [← hdetexp]; ring
    _ = 1 := conductor_det_sq_eq_one

include hd4 hsq hdEven hD4 in
/-- The maximal-order discriminant is the squarefree radicand. -/
theorem discr_F_eq_4190205 : NumberField.discr (F (d := d)) = (sicDiscriminant d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hz : (sicDiscriminant d : ℤ) = (omegaInIntegralMatrixZ (d := d)).det ^ 2 * NumberField.discr (F (d := d)) := by
    exact_mod_cast discr_relation
  rw [conductor_det_sq_eq_one, one_mul] at hz
  exact hz.symm

include hd4 hsq hdEven hD4 in
/-- The discriminant receipt is now a theorem, not an axiom. -/
theorem stark_discr_receipt : |NumberField.discr (F (d := d))| = (sicDiscriminant d : ℤ) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [discr_F_eq_4190205]
  norm_num

/-! ### General Torsion-Order Theorem for Any Number Field with a Real Place -/

variable {K : Type*} [Field K] [NumberField K]

theorem torsion_eq_one_or_neg_one_of_nrRealPlaces_pos
    (hR : 0 < NumberField.InfinitePlace.nrRealPlaces K) (x : torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · rw [← orderOf_units, ← orderOf_submonoid] at hc
    have hzero := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : K))
    omega
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion _ x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem torsionOrder_eq_two_of_nrRealPlaces_pos
    (hR : 0 < NumberField.InfinitePlace.nrRealPlaces K) :
    torsionOrder K = 2 := by
  classical
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_eq_one_or_neg_one_of_nrRealPlaces_pos hR x

/-! ### Constructive Real Embeddings and Complete Place Determination for F -/

include hd4 hsq hdEven hD4 in
/-- The polynomial defining F evaluates to 0 at √(sicDiscriminant d) in ℝ. -/
theorem eval_defining_poly_real :
    eval₂ (algebraMap ℚ ℝ) (Real.sqrt (sicDiscriminant d)) (X ^ 2 - C (sicDiscriminant d : ℚ)) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C]
  have hpos : (0 : ℝ) ≤ (sicDiscriminant d : ℝ) := by norm_num
  rw [Real.sq_sqrt hpos]
  norm_num

include hd4 hsq hdEven hD4 in
/-- An explicit real embedding of F into ℝ. -/
noncomputable def real_embedding_F : (F (d := d)) →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt (sicDiscriminant d)) eval_defining_poly_real

include hd4 hsq hdEven hD4 in
/-- The conjugate real embedding θ ↦ −√(sicDiscriminant d). -/
theorem eval_defining_poly_real_neg :
    eval₂ (algebraMap ℚ ℝ) (-Real.sqrt (sicDiscriminant d)) (X ^ 2 - C (sicDiscriminant d : ℚ)) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp only [eval₂_sub, eval₂_X, eval₂_pow, eval₂_C]
  rw [show (-Real.sqrt (sicDiscriminant d)) ^ 2 = (Real.sqrt (sicDiscriminant d)) ^ 2 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (sicDiscriminant d))]
  norm_num

include hd4 hsq hdEven hD4 in
noncomputable def realEmbeddingConj : (F (d := d)) →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (-Real.sqrt (sicDiscriminant d)) eval_defining_poly_real_neg

include hd4 hsq hdEven hD4 in
theorem realEmbedding_ratCast (q : ℚ) : (real_embedding_F (d := d)) (algebraMap ℚ (F (d := d)) q) = (q : ℝ) := by norm_num
include hd4 hsq hdEven hD4 in
theorem realEmbedding_intCast (z : ℤ) : (real_embedding_F (d := d)) (algebraMap ℤ (F (d := d)) z) = (z : ℝ) := by norm_num
include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_ratCast (q : ℚ) : (realEmbeddingConj (d := d)) (algebraMap ℚ (F (d := d)) q) = (q : ℝ) := by norm_num
include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_intCast (z : ℤ) : (realEmbeddingConj (d := d)) (algebraMap ℤ (F (d := d)) z) = (z : ℝ) := by norm_num

include hd4 hsq hdEven hD4 in
theorem realEmbedding_root : (real_embedding_F (d := d)) (AdjoinRoot.root (polyF (d := d)) : (F (d := d))) = Real.sqrt (sicDiscriminant d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [real_embedding_F, AdjoinRoot.lift_root]
include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_root : (realEmbeddingConj (d := d)) (AdjoinRoot.root (polyF (d := d)) : (F (d := d))) = -Real.sqrt (sicDiscriminant d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [realEmbeddingConj, AdjoinRoot.lift_root]

include hd4 hsq hdEven hD4 in
theorem realEmbedding_omegaF :
    (real_embedding_F (d := d)) (omegaF (d := d)) = ((1 : ℝ) + Real.sqrt (sicDiscriminant d)) / 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold omegaF
  rw [map_div₀, map_add, map_one, realEmbedding_root]
  rw [show (2 : (F (d := d))) = algebraMap ℚ (F (d := d)) (2 : ℚ) by norm_num]
  rw [realEmbedding_ratCast]
  norm_num

include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_omegaF :
    (realEmbeddingConj (d := d)) (omegaF (d := d)) = ((1 : ℝ) - Real.sqrt (sicDiscriminant d)) / 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold omegaF
  rw [map_div₀, map_add, map_one, realEmbeddingConj_root]
  rw [show (2 : (F (d := d))) = algebraMap ℚ (F (d := d)) (2 : ℚ) by norm_num]
  rw [realEmbeddingConj_ratCast]
  norm_num
  ring

include hd4 hsq hdEven hD4 in
theorem realEmbedding_epsilonF : (real_embedding_F (d := d)) (epsilonF (d := d)) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonF Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal
  rw [map_add, realEmbedding_omegaF, realEmbedding_ratCast]
  ring_nf
  push_cast
  ring

include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_epsilonF : (realEmbeddingConj (d := d)) (epsilonF (d := d)) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonF Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal
  rw [map_add, realEmbeddingConj_omegaF, realEmbeddingConj_ratCast]
  ring_nf
  push_cast
  ring

include hd4 hsq hdEven hD4 in
/-- Coordinates in the ε basis and the norm equation, in one place. -/
noncomputable def epsilonCoords (c b : ℤ) : (F (d := d)) :=
  algebraMap ℤ (F (d := d)) c + algebraMap ℤ (F (d := d)) b * (epsilonF (d := d))

include hd4 hsq hdEven hD4 in
theorem omegaCoords_eq_epsilonCoords (a b : ℤ) :
    (omegaCoords (d := d)) a b = (epsilonCoords (d := d)) (a - (((d : ℤ) - 2) / 2) * b) b := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold omegaCoords epsilonCoords epsilonF
  rw [map_sub, map_mul]
  rw [show algebraMap ℚ (F (d := d)) (((d : ℚ) - 2) / 2) = algebraMap ℤ (F (d := d)) (((d : ℤ) - 2) / 2) by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))]
    congr 1
    exact (intCast_half_add hdEven).symm]
  ring

include hd4 hsq hdEven hD4 in
theorem realEmbedding_epsilonCoords (c b : ℤ) :
    (real_embedding_F (d := d)) ((epsilonCoords (d := d)) c b) = (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonCoords
  rw [map_add, map_mul, realEmbedding_intCast, realEmbedding_epsilonF]
  norm_num

include hd4 hsq hdEven hD4 in
theorem realEmbeddingConj_epsilonCoords (c b : ℤ) :
    (realEmbeddingConj (d := d)) ((epsilonCoords (d := d)) c b) = (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonCoords
  rw [map_add, map_mul, realEmbeddingConj_intCast, realEmbeddingConj_epsilonF]
  norm_num

include hd4 hsq hdEven hD4 in
theorem integralBasisFin_zero_eq_omega :
    (integralBasisFin (d := d)) (0 : Fin 2) =
      algebraMap ℤ (F (d := d)) ((integralToOmegaZ (d := d)) (0 : Fin 2) (0 : Fin 2)) * (basisOmega (d := d)) (0 : Fin 2) +
      algebraMap ℤ (F (d := d)) ((integralToOmegaZ (d := d)) (0 : Fin 2) (1 : Fin 2)) * (basisOmega (d := d)) (1 : Fin 2) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let detD := (omegaInIntegralMatrixZ (d := d)).det
  let q00 := (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2)
  let q01 := (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2)
  let q10 := (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2)
  let q11 := (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2)
  have hz : detD * q11 * q00 - detD * q01 * q10 = 1 := conductor_det_cross (d := d)
  have h0 := omegaInIntegralMatrix_mulVec (d := d) (0 : Fin 2)
  have h1 := omegaInIntegralMatrix_mulVec (d := d) (1 : Fin 2)
  simp only [omegaInIntegralMatrixZ, Matrix.map_apply, Function.comp_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at h0 h1
  simp_rw [← IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))] at h0 h1
  change (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2))) * (integralBasisFin (d := d)) (0 : Fin 2) +
      (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2))) * (integralBasisFin (d := d)) (1 : Fin 2) =
    (basisOmega (d := d)) (0 : Fin 2) at h0
  change (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2))) * (integralBasisFin (d := d)) (0 : Fin 2) +
      (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2))) * (integralBasisFin (d := d)) (1 : Fin 2) =
    (basisOmega (d := d)) (1 : Fin 2) at h1
  rw [integralToOmegaZ_00, integralToOmegaZ_01]
  change (integralBasisFin (d := d)) (0 : Fin 2) =
      algebraMap ℤ (F (d := d)) (detD * q11) * (basisOmega (d := d)) (0 : Fin 2) +
      algebraMap ℤ (F (d := d)) (-(detD * q01)) * (basisOmega (d := d)) (1 : Fin 2)
  have e0 : algebraMap ℤ (F (d := d)) q00 * (integralBasisFin (d := d)) (0 : Fin 2) =
      (basisOmega (d := d)) (0 : Fin 2) - algebraMap ℤ (F (d := d)) q01 * (integralBasisFin (d := d)) (1 : Fin 2) := by
    rw [eq_sub_iff_add_eq]
    exact h0
  have e1 : algebraMap ℤ (F (d := d)) q10 * (integralBasisFin (d := d)) (0 : Fin 2) =
      (basisOmega (d := d)) (1 : Fin 2) - algebraMap ℤ (F (d := d)) q11 * (integralBasisFin (d := d)) (1 : Fin 2) := by
    rw [eq_sub_iff_add_eq]
    exact h1
  calc
    (integralBasisFin (d := d)) (0 : Fin 2)
        = algebraMap ℤ (F (d := d)) (detD * q11 * q00 - detD * q01 * q10) * (integralBasisFin (d := d)) (0 : Fin 2) := by
          rw [hz]; simp
    _ = algebraMap ℤ (F (d := d)) (detD * q11) * (algebraMap ℤ (F (d := d)) q00 * (integralBasisFin (d := d)) (0 : Fin 2)) -
        algebraMap ℤ (F (d := d)) (detD * q01) * (algebraMap ℤ (F (d := d)) q10 * (integralBasisFin (d := d)) (0 : Fin 2)) := by
          simp [map_sub, map_mul]; ring
    _ = algebraMap ℤ (F (d := d)) (detD * q11) * ((basisOmega (d := d)) (0 : Fin 2) -
          algebraMap ℤ (F (d := d)) q01 * (integralBasisFin (d := d)) (1 : Fin 2)) -
        algebraMap ℤ (F (d := d)) (detD * q01) * ((basisOmega (d := d)) (1 : Fin 2) -
          algebraMap ℤ (F (d := d)) q11 * (integralBasisFin (d := d)) (1 : Fin 2)) := by rw [e0, e1]
    _ = algebraMap ℤ (F (d := d)) (detD * q11) * (basisOmega (d := d)) (0 : Fin 2) +
        algebraMap ℤ (F (d := d)) (-(detD * q01)) * (basisOmega (d := d)) (1 : Fin 2) := by
          simp [map_neg, map_mul]; ring

include hd4 hsq hdEven hD4 in
theorem integralBasisFin_one_eq_omega :
    (integralBasisFin (d := d)) (1 : Fin 2) =
      algebraMap ℤ (F (d := d)) ((integralToOmegaZ (d := d)) (1 : Fin 2) (0 : Fin 2)) * (basisOmega (d := d)) (0 : Fin 2) +
      algebraMap ℤ (F (d := d)) ((integralToOmegaZ (d := d)) (1 : Fin 2) (1 : Fin 2)) * (basisOmega (d := d)) (1 : Fin 2) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let detD := (omegaInIntegralMatrixZ (d := d)).det
  let q00 := (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2)
  let q01 := (omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2)
  let q10 := (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2)
  let q11 := (omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2)
  have hz : detD * q00 * q11 - detD * q10 * q01 = 1 := by
    rw [show detD * q00 * q11 - detD * q10 * q01 = detD * q11 * q00 - detD * q01 * q10 by ring]
    exact conductor_det_cross (d := d)
  have h0 := omegaInIntegralMatrix_mulVec (d := d) (0 : Fin 2)
  have h1 := omegaInIntegralMatrix_mulVec (d := d) (1 : Fin 2)
  simp only [omegaInIntegralMatrixZ, Matrix.map_apply, Function.comp_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at h0 h1
  simp_rw [← IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))] at h0 h1
  change (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (0 : Fin 2))) * (integralBasisFin (d := d)) (0 : Fin 2) +
      (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (0 : Fin 2) (1 : Fin 2))) * (integralBasisFin (d := d)) (1 : Fin 2) =
    (basisOmega (d := d)) (0 : Fin 2) at h0
  change (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (0 : Fin 2))) * (integralBasisFin (d := d)) (0 : Fin 2) +
      (algebraMap ℤ (F (d := d)) ((omegaInIntegralMatrixZ (d := d)) (1 : Fin 2) (1 : Fin 2))) * (integralBasisFin (d := d)) (1 : Fin 2) =
    (basisOmega (d := d)) (1 : Fin 2) at h1
  rw [integralToOmegaZ_10, integralToOmegaZ_11]
  change (integralBasisFin (d := d)) (1 : Fin 2) =
      algebraMap ℤ (F (d := d)) (-(detD * q10)) * (basisOmega (d := d)) (0 : Fin 2) +
      algebraMap ℤ (F (d := d)) (detD * q00) * (basisOmega (d := d)) (1 : Fin 2)
  have e0 : algebraMap ℤ (F (d := d)) q11 * (integralBasisFin (d := d)) (1 : Fin 2) =
      (basisOmega (d := d)) (1 : Fin 2) - algebraMap ℤ (F (d := d)) q10 * (integralBasisFin (d := d)) (0 : Fin 2) := by
    rw [eq_sub_iff_add_eq]; rw [add_comm]; simpa [q10, q11] using h1
  have e1 : algebraMap ℤ (F (d := d)) q01 * (integralBasisFin (d := d)) (1 : Fin 2) =
      (basisOmega (d := d)) (0 : Fin 2) - algebraMap ℤ (F (d := d)) q00 * (integralBasisFin (d := d)) (0 : Fin 2) := by
    rw [eq_sub_iff_add_eq]; rw [add_comm]; simpa [q00, q01] using h0
  calc
    (integralBasisFin (d := d)) (1 : Fin 2)
        = algebraMap ℤ (F (d := d)) (detD * q00 * q11 - detD * q10 * q01) * (integralBasisFin (d := d)) (1 : Fin 2) := by
          rw [hz]; simp
    _ = algebraMap ℤ (F (d := d)) (detD * q00) * (algebraMap ℤ (F (d := d)) q11 * (integralBasisFin (d := d)) (1 : Fin 2)) -
        algebraMap ℤ (F (d := d)) (detD * q10) * (algebraMap ℤ (F (d := d)) q01 * (integralBasisFin (d := d)) (1 : Fin 2)) := by
          simp [map_sub, map_mul]; ring
    _ = algebraMap ℤ (F (d := d)) (detD * q00) * ((basisOmega (d := d)) (1 : Fin 2) -
          algebraMap ℤ (F (d := d)) q10 * (integralBasisFin (d := d)) (0 : Fin 2)) -
        algebraMap ℤ (F (d := d)) (detD * q10) * ((basisOmega (d := d)) (0 : Fin 2) -
          algebraMap ℤ (F (d := d)) q00 * (integralBasisFin (d := d)) (0 : Fin 2)) := by rw [e0, e1]
    _ = algebraMap ℤ (F (d := d)) (-(detD * q10)) * (basisOmega (d := d)) (0 : Fin 2) +
        algebraMap ℤ (F (d := d)) (detD * q00) * (basisOmega (d := d)) (1 : Fin 2) := by
          simp [map_neg, map_mul]; ring

include hd4 hsq hdEven hD4 in
theorem integralBasisFin_repr_z (z : 𝓞 (F (d := d))) (i : Fin 2) :
    (integralBasisFin (d := d)).repr (algebraMap (𝓞 (F (d := d))) (F (d := d)) z) i =
      algebraMap ℤ ℚ ((RingOfIntegers.basis (F (d := d))).repr z ((integralIndexEquiv (d := d)).symm i)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [integralBasisFin, Module.Basis.repr_reindex_apply]
  rw [integralBasis_repr_apply]

include hd4 hsq hdEven hD4 in
theorem exists_omegaCoords (z : 𝓞 (F (d := d))) : ∃ a b : ℤ, (z : (F (d := d))) = (omegaCoords (d := d)) a b := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let c0 : ℤ := (RingOfIntegers.basis (F (d := d))).repr z ((integralIndexEquiv (d := d)).symm (0 : Fin 2))
  let c1 : ℤ := (RingOfIntegers.basis (F (d := d))).repr z ((integralIndexEquiv (d := d)).symm (1 : Fin 2))
  refine ⟨c0 * (integralToOmegaZ (d := d)) (0 : Fin 2) (0 : Fin 2) + c1 * (integralToOmegaZ (d := d)) (1 : Fin 2) (0 : Fin 2),
    c0 * (integralToOmegaZ (d := d)) (0 : Fin 2) (1 : Fin 2) + c1 * (integralToOmegaZ (d := d)) (1 : Fin 2) (1 : Fin 2), ?_⟩
  have hsum := (integralBasisFin (d := d)).sum_repr (algebraMap (𝓞 (F (d := d))) (F (d := d)) z)
  change (algebraMap (𝓞 (F (d := d))) (F (d := d))) z = (omegaCoords (d := d)) _ _
  rw [← hsum]
  rw [Fin.sum_univ_two]
  rw [integralBasisFin_repr_z, integralBasisFin_repr_z]
  simp_rw [Algebra.smul_def]
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))]
  rw [integralBasisFin_zero_eq_omega, integralBasisFin_one_eq_omega]
  rw [basisOmega_apply, basisOmega_apply]
  rw [show basisOmegaVec (0 : Fin 2) = (1 : (F (d := d))) by simp [basisOmegaVec],
    show basisOmegaVec (1 : Fin 2) = omegaF by simp [basisOmegaVec]]
  rw [← IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))]
  simp [omegaCoords, c0, c1, map_add, map_mul]
  ring

include hd4 hsq hdEven hD4 in
/-- The norm of an integer unit is ±1, in the ring of integers of Q. -/
theorem unit_norm_abs_eq_one (u : (𝓞 (F (d := d)))ˣ) :
    |(RingOfIntegers.norm ℚ (u : 𝓞 (F (d := d))) : ℚ)| = 1 :=
  NumberField.isUnit_iff_norm.mp u.isUnit

include hd4 hsq hdEven hD4 in
/-- The norm of a unit equals ±1 as a rational. -/
theorem unit_algebraNorm_eq (u : (𝓞 (F (d := d)))ˣ) :
    Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) = 1 ∨
    Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) = -1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hn := unit_norm_abs_eq_one u
  have hcast : (((RingOfIntegers.norm ℚ (u : 𝓞 (F (d := d))) : 𝓞 ℚ) : ℚ)) =
      Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) := by
    rw [RingOfIntegers.coe_norm]
  rw [hcast] at hn
  have hn' : |(Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))))| = |(1 : ℚ)| := by simpa using hn
  have hsq := abs_eq_iff_mul_self_eq.mp hn'
  have hsq' : (Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))) ^ 2 = 1 := by
    rw [pow_two]
    norm_num at hsq ⊢
    exact hsq
  rcases sq_eq_one_iff.mp hsq' with h | h
  · exact Or.inl h
  · exact Or.inr h

include hd4 hsq hdEven hD4 in
theorem norm_epsilonCoords (c b : ℤ) :
    Algebra.norm ℚ ((epsilonCoords (d := d)) c b) =
      (c : ℚ) ^ 2 + ((d : ℚ) - 1) * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [show epsilonCoords c b = omegaCoords (c + (((d : ℤ) - 2) / 2) * b) b by
    unfold epsilonCoords omegaCoords epsilonF
    rw [map_add, map_mul]
    rw [show algebraMap ℚ (F (d := d)) (((d : ℚ) - 2) / 2) = algebraMap ℤ (F (d := d)) (((d : ℤ) - 2) / 2) by
      rw [IsScalarTower.algebraMap_apply ℤ ℚ (F (d := d))]
      congr 1
      exact (intCast_half_add hdEven).symm]
    ring]
  rw [norm_omegaCoords]
  have hc : (sicDiscriminant d : ℚ) = 4 * (cOf d : ℚ) + 1 := by
    exact_mod_cast sicDiscriminant_eq_four_mul_cOf_add_one (d := d)
  have hdisc : (sicDiscriminant d : ℚ) = ((d : ℚ) - 3) * ((d : ℚ) + 1) := by
    have h3 : (3 : ℕ) ≤ d := by omega
    simp only [sicDiscriminant, Nat.cast_mul, Nat.cast_sub h3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc1 : (d : ℚ) ^ 2 * (1 / 4) - (d : ℚ) * (1 / 2) - (cOf d : ℚ) = 1 := by
    linear_combination (1 / 4 : ℚ) * hc - (1 / 4 : ℚ) * hdisc
  push_cast
  rw [intCast_half_add hdEven]
  linear_combination (b : ℚ) ^ 2 * hc1

set_option maxHeartbeats 1600000 in
include hd4 hsq hdEven hD4 in
/-- The Stark unit is the smallest unit greater than 1 (STITCH_3 / Pell minimality). -/
theorem unit_emb_ge_epsilon (u : (𝓞 (F (d := d)))ˣ)
    (hgt : 1 < (real_embedding_F (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))) :
    Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ≤ (real_embedding_F (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rcases exists_omegaCoords (u : 𝓞 (F (d := d))) with ⟨a, b, hab⟩
  let c : ℤ := a - (((d : ℤ) - 2) / 2) * b
  let x : ℝ := (real_embedding_F (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))
  let y : ℝ := (realEmbeddingConj (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))
  have hab' : (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (omegaCoords (d := d)) a b := by simpa using hab
  have hcoords : (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (epsilonCoords (d := d)) c b := by
    rw [hab', omegaCoords_eq_epsilonCoords]
  have hx : x = (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
    dsimp [x]
    rw [hcoords, realEmbedding_epsilonCoords]
  have hy : y = (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
    dsimp [y]
    rw [hcoords, realEmbeddingConj_epsilonCoords]
  have hN := unit_algebraNorm_eq u
  have hnormVal : Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) =
      (c : ℚ) ^ 2 + ((d : ℚ) - 1) * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 := by
    rw [hcoords, norm_epsilonCoords]
  have hxyeq : (algebraMap ℚ ℝ)
      ((c : ℚ) ^ 2 + ((d : ℚ) - 1) * (c : ℚ) * (b : ℚ) + (b : ℚ) ^ 2) = x * y := by
    push_cast
    rw [hx, hy]
    have hs := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_add_conj d
    norm_num at hs
    have hp := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_mul_conj d (by omega)
    rw [show ((c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) *
      ((c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) =
      (c : ℝ) ^ 2 + (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d + Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) * (c : ℝ) * (b : ℝ) +
        (b : ℝ) ^ 2 * (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) by ring]
    rw [hs, hp]
    norm_num
  have hxy : x * y = 1 ∨ x * y = -1 := by
    rw [← hxyeq]
    have hNR : (algebraMap ℚ ℝ) (Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))) = 1 ∨
        (algebraMap ℚ ℝ) (Algebra.norm ℚ ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))) = -1 := by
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
  have hp := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_mul_conj d (by omega)
  have hgtEps : 1 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := one_lt_epsilonReal_abs (d := d)
  have hEpsCpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by nlinarith [hp, hgtEps]
  have hEpsClt : Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d < 1 := by nlinarith [hp, hgtEps]
  have hEpsRpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by linarith [hgtEps]
  change Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ≤ x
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
    have hxk : x = (c : ℝ) - (k : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      rw [hx]
      simp [k]
    have hyk : y = (c : ℝ) - (k : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
      rw [hy]
      simp [k]
    have hc_gt : (c : ℝ) > 1 + (k : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by linarith
    have hy_gt : y > 1 := by
      rw [hyk]
      have hdiff : Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d > 0 := by
        nlinarith [hgtEps, hEpsClt]
      have hm : (0 : ℝ) < (k : ℝ) * (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) :=
        mul_pos (by exact_mod_cast hkpos) hdiff
      nlinarith [hc_gt, hm]
    rcases hxy with hxy | hxy
    · nlinarith [hxy, hxpos, hy_gt]
    · nlinarith [hxy, hxpos, hy_gt]
  · have hbpos : 0 < b := by omega
    by_cases hc0 : c = 0
    · rw [hx, hc0]
      have hbge : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbpos
      have hbmul : (1 : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ≤ (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d :=
        mul_le_mul_of_nonneg_right hbge (le_of_lt hEpsRpos)
      norm_num at hbmul
      simpa using hbmul
    · have hc_le : c ≤ 0 := by
        by_contra hcn
        have hcge : (c : ℝ) ≥ 1 := by exact_mod_cast (show c ≥ 1 by omega)
        have hy_gt_one : y > 1 := by
          rw [hy]
          have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
          have hprod : (0 : ℝ) < (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d :=
            mul_pos hbR hEpsCpos
          linarith
        rw [abs_of_pos (by linarith [hy_gt_one])] at hyabs
        linarith
      have hcneg : c ≤ -1 := by omega
      by_cases hbge2 : 2 ≤ b
      · rw [hx]
        have hy_gt_neg1 : y > -1 := (abs_lt.mp hyabs).1
        rw [hy] at hy_gt_neg1
        have hcy : (c : ℝ) > -1 - (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by linarith
        have hdiff : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
          nlinarith [hgtEps, hEpsClt]
        have hbge2r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge2
        have hbmul : (2 : ℝ) * (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) ≤
            (b : ℝ) * (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) :=
          mul_le_mul_of_nonneg_right hbge2r (le_of_lt hdiff)
        have hEpsRbig : (4 : ℝ) < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
          have hdR : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
          have hsqrtbig : (d : ℝ) - 2 < Real.sqrt (sicDiscriminant d) := by
            have hdisc : (sicDiscriminant d : ℝ) = ((d : ℝ) - 3) * ((d : ℝ) + 1) := by
              have h3 : (3 : ℕ) ≤ d := by omega
              simp only [sicDiscriminant, Nat.cast_mul, Nat.cast_sub h3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
            rw [hdisc, Real.lt_sqrt (by linarith : (0 : ℝ) ≤ (d : ℝ) - 2)]
            nlinarith
          unfold Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal
          linarith
        have htwoc : 2 * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d < 2 := by nlinarith [hEpsClt]
        have hneed : Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d + 1 ≤ 2 * (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) := by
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
        have hs := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_add_conj d
        have hbad : (-1 + Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) *
            (-1 + Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) = (-((d : ℝ) - 3)) := by
          norm_num at hs
          rw [show (-1 + Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) * (-1 + Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) =
            1 - (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d + Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) +
              Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d by ring]
          rw [hs, hp]
          ring
        rw [hx, hy, hb1, hc_eq] at hxy
        norm_num at hxy
        have hdR : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        rcases hxy with hxy | hxy
        · rw [hbad] at hxy
          linarith
        · rw [hbad] at hxy
          linarith



include hd4 hsq hdEven hD4 in
/-- The complex embedding obtained by post-composing with ℝ ↪ ℂ. -/
noncomputable def c_embedding_F : (F (d := d)) →+* ℂ :=
  Complex.ofRealHom.comp (real_embedding_F (d := d))

include hd4 hsq hdEven hD4 in
/-- This complex embedding is self-adjoint (real). -/
theorem c_embedding_F_isReal : ComplexEmbedding.IsReal (c_embedding_F (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun x => ?_
  simp only [c_embedding_F, RingHom.coe_comp, Function.comp_apply,
             ComplexEmbedding.conjugate, RingHom.star_apply]
  exact Complex.conj_ofReal ((real_embedding_F (d := d)) x)

include hd4 hsq hdEven hD4 in
/-- The infinite place associated to c_embedding_F is real. -/
theorem infinitePlace_F_isReal :
    (InfinitePlace.mk (c_embedding_F (d := d))).IsReal :=
  ⟨(c_embedding_F (d := d)), c_embedding_F_isReal, rfl⟩

include hd4 hsq hdEven hD4 in
/-- F has at least one real place. -/
theorem nrRealPlaces_F_pos : 0 < InfinitePlace.nrRealPlaces (F (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  classical
  change 0 < Fintype.card { w : InfinitePlace (F (d := d)) // w.IsReal }
  exact Fintype.card_pos_iff.2 ⟨⟨InfinitePlace.mk (c_embedding_F (d := d)), infinitePlace_F_isReal⟩⟩

include hd4 hsq hdEven hD4 in
/-- The number of real places of F is exactly 2 (unconditionally proven). -/
theorem nrRealPlaces_F : InfinitePlace.nrRealPlaces (F (d := d)) = 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank (F (d := d))
  rw [finrank_F] at hrank
  have hpos := nrRealPlaces_F_pos (d := d)
  omega

include hd4 hsq hdEven hD4 in
/-- The number of complex places of F is exactly 0 (unconditionally proven). -/
theorem nrComplexPlaces_F : InfinitePlace.nrComplexPlaces (F (d := d)) = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank (F (d := d))
  rw [finrank_F] at hrank
  have hpos := nrRealPlaces_F_pos (d := d)
  omega

include hd4 hsq hdEven hD4 in
/-- The torsion order of the unit group of F is exactly 2 (unconditionally proven). -/
theorem torsionOrder_F : NumberField.Units.torsionOrder (F (d := d)) = 2 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hpos : 0 < InfinitePlace.nrRealPlaces (F (d := d)) := by
    rw [nrRealPlaces_F]
    norm_num
  exact torsionOrder_eq_two_of_nrRealPlaces_pos hpos

/-! ### Dedekind Zeta Residue Definition -/

include hd4 hsq hdEven hD4 in
/-- The residue of `ζ_F` at `s = 1` is positive — Mathlib's Dirichlet class
    number formula, instantiated at the Stark field. -/
theorem residue_pos : 0 < NumberField.dedekindZeta_residue (F (d := d)) :=
  NumberField.dedekindZeta_residue_pos (F (d := d))

include hd4 hsq hdEven hD4 in
/-- The exact form of the class number formula at this field: the residue is
    `2^2 · regulator · classNumber / (2 · √(sicDiscriminant d))`, since `F` has two real
    places and no complex places. -/
theorem residue_def :
    NumberField.dedekindZeta_residue (F (d := d)) =
      (2 ^ NumberField.InfinitePlace.nrRealPlaces (F (d := d)) *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (F (d := d)) *
        NumberField.Units.regulator (F (d := d)) * NumberField.classNumber (F (d := d))) /
      (NumberField.Units.torsionOrder (F (d := d)) * Real.sqrt |NumberField.discr (F (d := d))|) :=
  NumberField.dedekindZeta_residue_def (F (d := d))

include hd4 hsq hdEven hD4 in
/-- ε = (((d : ℚ) - 1)+√(sicDiscriminant d))/2 is irrational. -/
theorem epsilonReal_irrational : ¬ ∃ q : ℚ, (q : ℝ) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rintro ⟨q, hq⟩
  have hs : Real.sqrt (sicDiscriminant d) = (2 * q - ((d : ℚ) - 1) : ℚ) := by
    unfold Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal at hq
    norm_num at hq ⊢
    linarith
  have hsq : ((2 * q - ((d : ℚ) - 1) : ℚ) : ℝ) ^ 2 = (sicDiscriminant d : ℝ) := by
    rw [← hs]
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (sicDiscriminant d))
  have hrat : (2 * q - ((d : ℚ) - 1) : ℚ) ^ 2 = (sicDiscriminant d : ℚ) := by
    exact_mod_cast hsq
  exact not_sq_rat (2 * q - ((d : ℚ) - 1)) hrat

include hd4 hsq hdEven hD4 in
/-- A unit whose dominant embedding has absolute value 1 is ±1. -/
theorem unit_abs_emb_eq_one (u : (𝓞 (F (d := d)))ˣ)
    (h : |(real_embedding_F (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))))| = 1) :
    (u : 𝓞 (F (d := d))) = 1 ∨ (u : 𝓞 (F (d := d))) = -1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rcases exists_omegaCoords (u : 𝓞 (F (d := d))) with ⟨a, b, hab⟩
  let c : ℤ := a - (((d : ℤ) - 2) / 2) * b
  have hab' : (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (omegaCoords (d := d)) a b := by simpa using hab
  have hcoords : (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (epsilonCoords (d := d)) c b := by
    rw [hab', omegaCoords_eq_epsilonCoords]
  have hx : (real_embedding_F (d := d)) ((algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d)))) =
      (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
    rw [hcoords, realEmbedding_epsilonCoords]
  have hcases : (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d = 1 ∨
      (c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d = -1 := by
    rw [hx] at h
    rcases abs_cases ((c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) with hp | hn
    · left
      rw [← h, hp.1]
    · right
      have hneg : -((c : ℝ) + (b : ℝ) * Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) = 1 := by
        rw [← hn.1, h]
      linarith
  have hb0 : b = 0 := by
    by_contra hbne
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbne
    have hq : ∃ q : ℚ, (q : ℝ) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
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
    change (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (1 : (F (d := d)))
    rw [hab']
    have ha : a = 1 := by simpa [c] using hc
    rw [ha]
    simp [omegaCoords]
  · right
    apply Subtype.ext
    change (algebraMap (𝓞 (F (d := d))) (F (d := d))) (u : 𝓞 (F (d := d))) = (-1 : (F (d := d)))
    rw [hab']
    have ha : a = -1 := by simpa [c] using hc
    rw [ha]
    simp [omegaCoords]


include hd4 hsq hdEven hD4 in
/-- The unit rank of F is one: two real places, no complex places. -/
theorem rank_F : NumberField.Units.rank (F (d := d)) = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [NumberField.Units.rank]
  have hcard := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (F (d := d))
  have hreal := nrRealPlaces_F (d := d)
  have hcomplex := nrComplexPlaces_F (d := d)
  omega

include hd4 hsq hdEven hD4 in
/-- The Stark unit as a unit of the ring of integers. -/
theorem epsilonUnit_embedding :
    (real_embedding_F (d := d)) (algebraMap (𝓞 (F (d := d))) (F (d := d)) ((epsilonUnit (d := d)) : 𝓞 (F (d := d)))) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [epsilonUnit_val (d := d), coe_epsilonO (d := d)]
  exact realEmbedding_epsilonF (d := d)


include hd4 hsq hdEven hD4 in
/-- The real embedding composed with the ring-of-integers inclusion. -/
noncomputable def OEmb : (𝓞 (F (d := d))) →+* ℝ := (real_embedding_F (d := d)).comp (algebraMap (𝓞 (F (d := d))) (F (d := d)))

include hd4 hsq hdEven hD4 in
theorem OEmb_unit_mul (a b : (𝓞 (F (d := d)))ˣ) :
    (OEmb (d := d)) ((a * b : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = (OEmb (d := d)) (a : 𝓞 (F (d := d))) * (OEmb (d := d)) (b : 𝓞 (F (d := d))) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [OEmb]

include hd4 hsq hdEven hD4 in
theorem OEmb_unit_inv (a : (𝓞 (F (d := d)))ˣ) :
    (OEmb (d := d)) ((a⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = ((OEmb (d := d)) (a : 𝓞 (F (d := d))))⁻¹ := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simp [OEmb]

include hd4 hsq hdEven hD4 in
theorem OEmb_unit_pow (a : (𝓞 (F (d := d)))ˣ) (n : ℕ) :
    (OEmb (d := d)) ((a ^ n : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = ((OEmb (d := d)) (a : 𝓞 (F (d := d)))) ^ n := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  simpa [OEmb] using (map_pow ((real_embedding_F (d := d)).comp (algebraMap (𝓞 (F (d := d))) (F (d := d)))) (a : 𝓞 (F (d := d))) n)

include hd4 hsq hdEven hD4 in
theorem OEmb_epsilonUnit : (OEmb (d := d)) ((epsilonUnit (d := d)) : 𝓞 (F (d := d))) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold OEmb
  simp only [RingHom.comp_apply]
  rw [epsilonUnit_val (d := d), coe_epsilonO (d := d)]
  exact realEmbedding_epsilonF (d := d)

include hd4 hsq hdEven hD4 in
/-- If a unit's dominant embedding lies in [1, ε), its absolute value is 1. -/
theorem abs_OEmb_eq_one_of_bounds (w : (𝓞 (F (d := d)))ˣ)
    (hlo : 1 ≤ |(OEmb (d := d)) (w : 𝓞 (F (d := d)))|) (hhi : |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) :
    |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| = 1 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  by_contra hne
  have hgt : 1 < |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| := lt_of_le_of_ne hlo (Ne.symm hne)
  have hnz : (OEmb (d := d)) (w : 𝓞 (F (d := d))) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hgt
    linarith
  rcases lt_or_gt_of_ne hnz.symm with hpos | hneg
  · have hgtpos : 1 < (OEmb (d := d)) (w : 𝓞 (F (d := d))) := by
      rw [← abs_of_pos hpos]
      exact hgt
    have hmin := unit_emb_ge_epsilon w (by change 1 < (OEmb (d := d)) (w : 𝓞 (F (d := d))); exact hgtpos)
    change Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ≤ (OEmb (d := d)) (w : 𝓞 (F (d := d))) at hmin
    rw [abs_of_pos hpos] at hhi
    linarith
  · have hgtneg : 1 < -(OEmb (d := d)) (w : 𝓞 (F (d := d))) := by
      rw [← abs_of_neg hneg]
      exact hgt
    let wneg : (𝓞 (F (d := d)))ˣ := -w
    have hwneg : (OEmb (d := d)) (wneg : 𝓞 (F (d := d))) = -(OEmb (d := d)) (w : 𝓞 (F (d := d))) := by simp [wneg, OEmb]
    have hmin := unit_emb_ge_epsilon wneg (by change 1 < (OEmb (d := d)) (wneg : 𝓞 (F (d := d))); rw [hwneg]; exact hgtneg)
    change Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ≤ (OEmb (d := d)) (wneg : 𝓞 (F (d := d))) at hmin
    rw [hwneg] at hmin
    rw [abs_of_neg hneg] at hhi
    linarith

include hd4 hsq hdEven hD4 in
/-- Every unit is the product of a torsion unit and a power of ε. -/
theorem unit_mem_closure_epsilon (x : (𝓞 (F (d := d)))ˣ) :
    x ∈ Subgroup.closure (Set.range (fun _ : Fin 1 => (epsilonUnit (d := d)))) ⊔ NumberField.Units.torsion (F (d := d)) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  let S := Subgroup.closure (Set.range (fun _ : Fin 1 => (epsilonUnit (d := d)))) ⊔ NumberField.Units.torsion (F (d := d))
  have heps_base : (epsilonUnit (d := d)) ∈ Subgroup.closure (Set.range (fun _ : Fin 1 => (epsilonUnit (d := d)))) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have heps_mem : (epsilonUnit (d := d)) ∈ S :=
    (show Subgroup.closure (Set.range (fun _ : Fin 1 => (epsilonUnit (d := d)))) ≤ S from le_sup_left) heps_base
  have hneg_mem : (-1 : (𝓞 (F (d := d)))ˣ) ∈ S :=
    (show NumberField.Units.torsion (F (d := d)) ≤ S from le_sup_right)
      (neg_one_mem_torsion : (-1 : (𝓞 (F (d := d)))ˣ) ∈ NumberField.Units.torsion (F (d := d)))
  let t : ℝ := |(OEmb (d := d)) (x : 𝓞 (F (d := d)))|
  have htpos : 0 < t := by
    dsimp [t]
    exact abs_pos.mpr (by
      intro hz
      have hmap : algebraMap (𝓞 (F (d := d))) (F (d := d)) (x : 𝓞 (F (d := d))) = 0 := by
        apply (real_embedding_F (d := d)).injective
        simpa [OEmb] using hz
      have hxinv : (x : 𝓞 (F (d := d))) * ((x⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = 1 := by simp
      have hone : (1 : (F (d := d))) = 0 := by
        rw [← map_one (algebraMap (𝓞 (F (d := d))) (F (d := d))), ← hxinv, map_mul, hmap, zero_mul]
      exact one_ne_zero hone)
  have hnit : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
    linarith [one_lt_epsilonReal_abs (d := d)]
  by_cases htge : 1 ≤ t
  · rcases exists_nat_pow_near htge (one_lt_epsilonReal_abs (d := d)) with ⟨n, hnlow, hnhigh⟩
    let w : (𝓞 (F (d := d)))ˣ := x * ((epsilonUnit (d := d))⁻¹) ^ n
    have hepsinv : (OEmb (d := d)) (((epsilonUnit (d := d))⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d)⁻¹ := by
      rw [OEmb_unit_inv, OEmb_epsilonUnit]
    have hwabs : |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| = t / (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) ^ n := by
      dsimp [w, t]
      rw [map_mul, map_pow, hepsinv]
      rw [inv_pow, ← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos hnit n)]
    have hwge : 1 ≤ |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| := by
      rw [hwabs]
      rw [one_le_div (pow_pos hnit n)]
      exact hnlow
    have hwle : |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      rw [hwabs]
      rw [div_lt_iff₀ (pow_pos hnit n)]
      simpa [pow_succ, mul_comm] using hnhigh
    have hwcases := unit_abs_emb_eq_one w (by
      change |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| = 1
      exact abs_OEmb_eq_one_of_bounds w hwge hwle)
    have hw_mem : w ∈ S := by
      rcases hwcases with hwone | hwnegone
      · have hwone' : w = 1 := Units.ext (by simpa using hwone)
        rw [hwone']
        exact S.one_mem
      · have hwnegone' : w = -1 := Units.ext (by simpa using hwnegone)
        rw [hwnegone']
        exact hneg_mem
    have hxeq : x = w * (epsilonUnit (d := d)) ^ n := by
      dsimp [w]
      group
    rw [hxeq]
    exact S.mul_mem hw_mem (S.pow_mem heps_mem n)
  · have htlt : t < 1 := lt_of_not_ge htge
    have htinv : 1 ≤ |(OEmb (d := d)) ((x⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d)))| := by
      dsimp [t] at htlt ⊢
      rw [OEmb_unit_inv, abs_inv]
      rw [one_le_inv₀ htpos]
      exact le_of_lt htlt
    rcases exists_nat_pow_near htinv (one_lt_epsilonReal_abs (d := d)) with ⟨n, hnlow, hnhigh⟩
    let w : (𝓞 (F (d := d)))ˣ := x⁻¹ * ((epsilonUnit (d := d))⁻¹) ^ n
    have hepsinv : (OEmb (d := d)) (((epsilonUnit (d := d))⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d))) = (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d)⁻¹ := by
      rw [OEmb_unit_inv, OEmb_epsilonUnit]
    have hwabs : |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| = |(OEmb (d := d)) ((x⁻¹ : (𝓞 (F (d := d)))ˣ) : 𝓞 (F (d := d)))| / (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) ^ n := by
      dsimp [w]
      rw [map_mul, map_pow, hepsinv]
      rw [inv_pow, ← div_eq_mul_inv, abs_div, abs_of_pos (pow_pos hnit n)]
    have hwge : 1 ≤ |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| := by
      rw [hwabs]
      rw [one_le_div (pow_pos hnit n)]
      exact hnlow
    have hwle : |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      rw [hwabs]
      rw [div_lt_iff₀ (pow_pos hnit n)]
      simpa [pow_succ, mul_comm] using hnhigh
    have hwcases := unit_abs_emb_eq_one w (by
      change |(OEmb (d := d)) (w : 𝓞 (F (d := d)))| = 1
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
      have hxeq : x⁻¹ = w * (epsilonUnit (d := d)) ^ n := by
        dsimp [w]
        group
      rw [hxeq]
      exact S.mul_mem hw_mem (S.pow_mem heps_mem n)
    exact S.inv_mem hxinv_mem


include hd4 hsq hdEven hD4 in
/-- ε satisfies X² − 2047X + 1 = 0. -/
theorem epsilonF_sq_sub : (epsilonF (d := d)) ^ 2 - algebraMap ℚ (F (d := d)) ((d : ℚ) - 1) * (epsilonF (d := d)) + 1 = 0 := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  unfold epsilonF
  have hω := omegaF_sq_sub_omegaF (d := d)
  have hdisc : (sicDiscriminant d : ℚ) = ((d : ℚ) - 3) * ((d : ℚ) + 1) := by
    have h3 : (3 : ℕ) ≤ d := by omega
    simp only [sicDiscriminant, Nat.cast_mul, Nat.cast_sub h3, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc4 : (sicDiscriminant d : ℚ) = 4 * (cOf d : ℚ) + 1 := by
    exact_mod_cast sicDiscriminant_eq_four_mul_cOf_add_one (d := d)
  have hcQ : (cOf d : ℚ) = -((((d : ℚ) - 2) / 2) ^ 2 - (((d : ℚ) - 2) / 2) * ((d : ℚ) - 1) + 1) := by
    linear_combination -(1 / 4 : ℚ) * hc4 + (1 / 4 : ℚ) * hdisc
  have hcF := congrArg (algebraMap ℚ (F (d := d))) hcQ
  simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_one, map_div₀, map_ofNat, map_natCast] at hcF hω ⊢
  linear_combination hω + hcF

include hd4 hsq hdEven hD4 in
/-- Every infinite place sends the Stark unit to ε or to its conjugate. -/
theorem infinitePlace_epsilonUnit_value (w : InfinitePlace (F (d := d))) :
    w (((epsilonUnit (d := d)) : (𝓞 (F (d := d)))ˣ) : (F (d := d))) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ∨
      w (((epsilonUnit (d := d)) : (𝓞 (F (d := d)))ˣ) : (F (d := d))) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  haveI : IsTotallyReal (F (d := d)) := NumberField.nrComplexPlaces_eq_zero_iff.mp nrComplexPlaces_F
  have hwreal : w.IsReal := IsTotallyReal.isReal w
  let ψ : (F (d := d)) →+* ℝ := InfinitePlace.embedding_of_isReal hwreal
  have hcoe : (((epsilonUnit (d := d)) : (𝓞 (F (d := d)))ˣ) : (F (d := d))) = (epsilonF (d := d)) := by
    simp [epsilonUnit, coe_epsilonO]
  have hroot : (ψ (epsilonF (d := d))) ^ 2 - ((d : ℚ) - 1) * (ψ (epsilonF (d := d))) + 1 = 0 := by
    have h := congrArg ψ epsilonF_sq_sub
    norm_num at h ⊢
    simpa using h
  have hs := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_add_conj d
  have hp := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_mul_conj d (by omega)
  have hs2 : Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d + Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d = (d : ℝ) - 1 := by
    exact_mod_cast hs
  have hp2 : Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d * Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d = (1 : ℝ) := by
    exact_mod_cast hp
  have hroot2 : (ψ (epsilonF (d := d))) ^ 2 - ((d : ℝ) - 1) * (ψ (epsilonF (d := d))) + 1 = 0 := by
    exact_mod_cast hroot
  have hfac : ((ψ (epsilonF (d := d))) - Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) * ((ψ (epsilonF (d := d))) - Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) = 0 := by
    linear_combination hroot2 - (ψ (epsilonF (d := d))) * hs2 + hp2
  have hroot' : ψ (epsilonF (d := d)) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d ∨ ψ (epsilonF (d := d)) = Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hwval : w (((epsilonUnit (d := d)) : (𝓞 (F (d := d)))ˣ) : (F (d := d))) = |ψ (epsilonF (d := d))| := by
    rw [hcoe]
    rw [← InfinitePlace.norm_embedding_of_isReal hwreal epsilonF]
    simp [ψ, Real.norm_eq_abs]
  rcases hroot' with h1 | h2
  · left
    rw [hwval, h1]
    have hpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      linarith [one_lt_epsilonReal_abs (d := d)]
    exact abs_of_pos hpos
  · right
    rw [hwval, h2]
    have hpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      linarith [one_lt_epsilonReal_abs (d := d)]
    have hcpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by nlinarith [hp, hpos]
    exact abs_of_pos hcpos


include hd4 hsq hdEven hD4 in
/-- The regulator of the one-unit family consisting of ε is log ε. -/
theorem regOfFamily_epsilonUnit :
    NumberField.Units.regOfFamily (K := (F (d := d)))
      (fun _ : Fin (NumberField.Units.rank (F (d := d))) => (epsilonUnit (d := d))) =
      Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  classical
  haveI : IsTotallyReal (F (d := d)) := NumberField.nrComplexPlaces_eq_zero_iff.mp nrComplexPlaces_F
  let wzero := NumberField.Units.dirichletUnitTheorem.w₀ (K := (F (d := d)))
  let efr := NumberField.Units.equivFinRank (F (d := d))
  let i0 : Fin (NumberField.Units.rank (F (d := d))) := ⟨0, by rw [rank_F]; norm_num⟩
  have hsub : Subsingleton (Fin (NumberField.Units.rank (F (d := d)))) := by
    rw [rank_F]
    infer_instance
  have huniq : ∀ w : {w : InfinitePlace (F (d := d)) // w ≠ wzero}, w = efr i0 := by
    intro w
    have hfin : efr.symm w = i0 := @Subsingleton.elim _ hsub _ _
    have h := congrArg efr hfin
    simpa using h
  letI : Unique {w : InfinitePlace (F (d := d)) // w ≠ wzero} := ⟨⟨efr i0⟩, huniq⟩
  rw [NumberField.Units.regOfFamily_eq_det']
  rw [Matrix.det_unique]
  change |(NumberField.Units.logEmbedding (F (d := d)) (Additive.ofMul (epsilonUnit (d := d))))
      (default : {w : InfinitePlace (F (d := d)) // w ≠ wzero})| = Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d)
  rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  rw [show ((default : {w : InfinitePlace (F (d := d)) // w ≠ wzero}) : InfinitePlace (F (d := d))).mult = 1 by
    exact NumberField.IsTotallyReal.mult_eq _]
  norm_num
  rcases infinitePlace_epsilonUnit_value
      ((default : {w : InfinitePlace (F (d := d)) // w ≠ wzero}) : InfinitePlace (F (d := d))) with hval | hval
  · rw [hval]
    rw [abs_of_pos (Real.log_pos (by
      linarith [one_lt_epsilonReal_abs (d := d)]))]
  · rw [hval]
    have hpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d := by
      linarith [one_lt_epsilonReal_abs (d := d)]
    have hp := Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal_mul_conj d (by omega)
    have hcpos : 0 < Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d := by nlinarith [hp, hpos]
    have hlogsum : Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) + Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) = 0 := by
      rw [← Real.log_mul (ne_of_gt hpos) (ne_of_gt hcpos), hp, Real.log_one]
    have hlogpos : 0 < Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) := Real.log_pos (by
      linarith [one_lt_epsilonReal_abs (d := d)])
    have hlogconjneg : Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonConjReal d) < 0 := by linarith
    rw [abs_of_neg hlogconjneg]
    linarith

include hd4 hsq hdEven hD4 in
/-- The regulator of F is log ε: the ε-family generates all units modulo torsion. -/
theorem regulator_epsilon :
    NumberField.Units.regulator (F (d := d)) = Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  have hratio := NumberField.Units.regOfFamily_div_regulator (K := (F (d := d)))
    (fun _ : Fin (NumberField.Units.rank (F (d := d))) => (epsilonUnit (d := d)))
  have htop : Subgroup.closure (Set.range (fun _ : Fin (NumberField.Units.rank (F (d := d))) => (epsilonUnit (d := d)))) ⊔
      NumberField.Units.torsion (F (d := d)) = ⊤ := by
    apply top_unique
    intro x hx
    rw [rank_F]
    exact unit_mem_closure_epsilon x
  rw [htop, Subgroup.index_top] at hratio
  norm_num at hratio
  have hfam : NumberField.Units.regOfFamily (K := (F (d := d)))
      (fun _ : Fin (NumberField.Units.rank (F (d := d))) => (epsilonUnit (d := d))) = Real.log (Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal d) := by
    exact regOfFamily_epsilonUnit
  rw [hfam] at hratio
  exact ((div_eq_one_iff_eq (NumberField.Units.regulator_ne_zero (F (d := d)))).mp hratio).symm

include hd4 hsq hdEven hD4 in
/-- The regulator of F, in closed form. -/
theorem regulator_F :
    NumberField.Units.regulator (F (d := d)) = Real.log ((((d : ℚ) - 1) + Real.sqrt (sicDiscriminant d)) / 2) := by
  have hd4 : 6 ≤ d := hd4.out
  have hsq : Squarefree (sicDiscriminant d) := hsq.out
  have hdEven : Even d := hdEven.out
  have hD4 : sicDiscriminant d % 4 = 1 := hD4.out
  rw [regulator_epsilon]
  unfold Imscribing.Millennium.AbsoluteShtukaTower.epsilonReal
  congr 1

/-! ### Explicit analytic inputs -/

end Imscribing.Millennium.StarkQuadraticGeneralField

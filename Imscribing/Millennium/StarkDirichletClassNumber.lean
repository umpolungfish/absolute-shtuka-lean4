/-
  The Dirichlet class number formula for a real quadratic field, derived
  from Mathlib's analytic class number formula (`dedekindZeta_residue_def`)
  together with the factorization `ζ_F(s) = ζ(s) · L(s, χ_D)` in the
  half-plane of absolute convergence.

  For a package satisfying: `F` a number field of degree 2, discriminant
  `D` (squarefree, odd, `D ≡ 1 (mod 4)`), two real places, no complex
  places, torsion order 2, and regulator `log ε` for a unit `ε > 1`, the
  residue computation gives

    `2 · h_F · log ε = √D · L(1, χ_D)`,

  and combining with the Kronecker derivative relation
  `2 · L'(0, χ_D) = √D · L(1, χ_D)` yields `L'(0, χ_D).re = h_F · log ε`.

  Instantiated at `D = 4190205` with `F = StarkClassNumberField.F`, and
  fed with the derivative value `L'(0, χ) = 64 · log ε₂₀₄₈` from
  `stark_master_closure_unconditional`, this derives
  `NumberField.classNumber F = 64` rather than assuming it: the class
  number is determined by the regulator equation, with `log ε ≠ 0`
  cancelling. This discharges the `classNumber` hypothesis of
  `StarkClassNumberField.StarkAnalyticInputs` and the `h` input of
  `knr_from_class_number_formula`.
-/
module
import Mathlib
import Imscribing.Millennium.StarkQuadraticGeneral
import Imscribing.Millennium.StarkQuadraticGeneralSign
import Imscribing.Millennium.StarkZetaFactorization
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.Stark_Resolution
import Imscribing.Millennium.StarkTower2k
import Imscribing.Millennium.StarkAudit

namespace Imscribing.Millennium.StarkGeneral

open Filter Topology NumberField

variable {D : ℕ} {F : Type*} [Field F] [NumberField F]

/-- The arithmetic package of a real quadratic field of discriminant `D`
needed for the residue computation: degree 2, `D` squarefree odd with
`D ≡ 1 (mod 4)`, signature `(2, 0)`, torsion order 2, and regulator
`log ε` with `ε > 1`. -/
structure RealQuadraticPackage (D : ℕ) (F : Type*) [Field F] [NumberField F] where
  hdeg2 : Module.finrank ℚ F = 2
  hD1 : 1 < D
  hsq : Squarefree D
  hodd : Odd D
  h2 : 2 ≤ D
  hD4 : D % 4 = 1
  eps : ℝ
  heps : 1 < eps
  regulator_eq : NumberField.Units.regulator F = Real.log eps
  discr_eq : NumberField.discr F = (D : ℤ)
  nrR : InfinitePlace.nrRealPlaces F = 2
  nrC : InfinitePlace.nrComplexPlaces F = 0
  tor2 : NumberField.Units.torsionOrder F = 2

/-- The residue of the Dedekind zeta function at `s = 1` for a package:
`res(ζ_F, 1) = 2 · h_F · log ε / √D`. -/
theorem RealQuadraticPackage.residue_value (pkg : RealQuadraticPackage D F) :
    NumberField.dedekindZeta_residue F =
      2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps / Real.sqrt (D : ℝ) := by
  have hD1 := pkg.hD1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsqrtne : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hden : (2 : ℝ) * Real.sqrt (D : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hsqrtne
  rw [NumberField.dedekindZeta_residue_def F, pkg.nrR, pkg.nrC, pkg.regulator_eq,
    pkg.tor2, pkg.discr_eq]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg D)]
  rw [div_eq_div_iff hden hsqrtne]
  ring

/-- **Dirichlet class number formula** for a real quadratic package:
`2 · h_F · log ε = √D · L(1, χ_D)`. The two computations of the residue
of `ζ_F` at `s = 1` (analytic class number formula on one side,
`ζ · L(χ_D)` factorization on the other) are identified by uniqueness
of limits along `𝓝[>] 1`. -/
theorem dirichlet_class_number_formula [NeZero D] (pkg : RealQuadraticPackage D F)
    (hfact : ∀ s : ℝ, 1 < s →
      NumberField.dedekindZeta F (s : ℂ) =
        riemannZeta (s : ℂ) *
          ZMod.LFunction (StarkQuadraticGeneral.quadChar D) (s : ℂ)) :
    2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps =
      Real.sqrt (D : ℝ) *
        (ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1).re := by
  have hsum : ∑ j : ZMod D, StarkQuadraticGeneral.quadChar D j = 0 := by
    simpa [StarkQuadraticGeneral.quadChar_apply] using
      StarkQuadraticGeneral.quadChar'_sum_zero D pkg.hsq pkg.hodd pkg.h2
  have hdiff : Differentiable ℂ
      (ZMod.LFunction (StarkQuadraticGeneral.quadChar D)) :=
    ZMod.differentiable_LFunction_of_sum_zero hsum
  have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto).mono_left
      nhdsWithin_le_nhds
  have hcontL : Tendsto
      (fun s : ℝ => ZMod.LFunction (StarkQuadraticGeneral.quadChar D) (s : ℂ))
      (𝓝[>] 1) (𝓝 (ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1)) :=
    hdiff.continuous.continuousAt.tendsto.comp hof
  have hmul : Tendsto (fun s : ℝ => (s - 1) * riemannZeta (s : ℂ) *
      ZMod.LFunction (StarkQuadraticGeneral.quadChar D) (s : ℂ)) (𝓝[>] 1)
      (𝓝 (ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1)) := by
    simpa [mul_assoc] using
      StarkZetaFactorization.riemannZeta_residue_one.mul hcontL
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F
  have hreal : Tendsto (fun s : ℝ => (s - 1) * riemannZeta (s : ℂ) *
      ZMod.LFunction (StarkQuadraticGeneral.quadChar D) (s : ℂ)) (𝓝[>] 1)
      (𝓝 (((2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps /
        Real.sqrt (D : ℝ) : ℝ) : ℂ))) := by
    rw [← pkg.residue_value]
    refine Tendsto.congr' ?_ hres
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have h1 : 1 < s := by simpa using hs
    rw [hfact s h1]
    ring
  have heq : (((2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps /
        Real.sqrt (D : ℝ) : ℝ) : ℂ)) =
      ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1 :=
    tendsto_nhds_unique hreal hmul
  have hre : 2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps /
        Real.sqrt (D : ℝ) =
      (ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1).re := by
    have h := congrArg Complex.re heq
    simpa using h
  have hD1 := pkg.hD1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsqrtne : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have h2 : (2 * (NumberField.classNumber F : ℝ) * Real.log pkg.eps /
        Real.sqrt (D : ℝ)) * Real.sqrt (D : ℝ) =
      (ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1).re *
        Real.sqrt (D : ℝ) :=
    congrArg (fun y => y * Real.sqrt (D : ℝ)) hre
  rw [div_mul_cancel₀ _ hsqrtne] at h2
  rw [h2, mul_comm]

/-- **Kronecker closure**: the Dirichlet formula together with the
Kronecker derivative relation `2 · L0 = √D · L(1, χ_D)` forces
`L0.re = h_F · log ε`. -/
theorem stark_general_kronecker_closure [NeZero D] (pkg : RealQuadraticPackage D F)
    (hfact : ∀ s : ℝ, 1 < s →
      NumberField.dedekindZeta F (s : ℂ) =
        riemannZeta (s : ℂ) *
          ZMod.LFunction (StarkQuadraticGeneral.quadChar D) (s : ℂ))
    (L0 : ℂ)
    (hchain : 2 * L0 =
      ((Real.sqrt (D : ℝ) : ℝ) : ℂ) *
        ZMod.LFunction (StarkQuadraticGeneral.quadChar D) 1) :
    L0.re = (NumberField.classNumber F : ℝ) * Real.log pkg.eps := by
  have hcnf := dirichlet_class_number_formula pkg hfact
  have h := congrArg Complex.re hchain
  simp [Complex.mul_re] at h
  linarith

/-- The package for the Stark field `F` of discriminant `4190205`. -/
noncomputable def package4190205 :
    RealQuadraticPackage 4190205 Imscribing.Millennium.StarkClassNumberField.F where
  hdeg2 := Imscribing.Millennium.StarkClassNumberField.finrank_F
  hD1 := by norm_num
  hsq := Imscribing.Millennium.StarkClassNumberField.discr_radicand_squarefree
  hodd := Imscribing.Millennium.StarkCharacterD2048.con_odd
  h2 := by norm_num
  hD4 := Imscribing.Millennium.StarkCharacterD2048.con_mod_four
  eps := (2047 + Real.sqrt 4190205) / 2
  heps := by
    have h1 : (1 : ℝ) < Real.sqrt 4190205 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    linarith
  regulator_eq := Imscribing.Millennium.StarkClassNumberField.regulator_F
  discr_eq := Imscribing.Millennium.StarkClassNumberField.discr_F_eq_4190205
  nrR := Imscribing.Millennium.StarkClassNumberField.nrRealPlaces_F
  nrC := Imscribing.Millennium.StarkClassNumberField.nrComplexPlaces_F
  tor2 := Imscribing.Millennium.StarkClassNumberField.torsionOrder_F

/-- The factorization `ζ_F(s) = ζ(s) · L(s, χ)` at `D = 4190205`, with
the L-function written via `quadChar 4190205` (definitionally the
`qchar` of `StarkZetaFactorization`). -/
theorem hfact4190205 (s : ℝ) (hs : 1 < s) :
    NumberField.dedekindZeta Imscribing.Millennium.StarkClassNumberField.F (s : ℂ) =
      riemannZeta (s : ℂ) *
        ZMod.LFunction (StarkQuadraticGeneral.quadChar 4190205) (s : ℂ) := by
  have h := StarkZetaFactorization.dedekindZeta_eq_zeta_mul_LFunction
    (s := (s : ℂ)) (by simpa using hs)
  exact h

/-- **The class number of the Stark field is 64**, derived rather than
assumed: the Dirichlet formula (from `package4190205` and `hfact4190205`)
equates `√D · L(1,χ).re` with `2 · h_F · log ε`, while the Kronecker
relation and the derivative value `L'(0,χ) = 64 · log ε₂₀₄₈` from
`stark_master_closure_unconditional` evaluate the same quantity as
`128 · log ε`; cancelling the nonzero `log ε` determines `h_F`. -/
theorem classNumber_F_eq_64 :
    NumberField.classNumber Imscribing.Millennium.StarkClassNumberField.F = 64 := by
  haveI : NeZero (4190205 : ℕ) := ⟨by norm_num⟩
  have hcnf := dirichlet_class_number_formula package4190205 hfact4190205
  have hderiv : deriv (ZMod.LFunction (StarkQuadraticGeneral.quadChar 4190205)) 0 =
      (((64 : ℕ) : ℝ) *
        Real.log (Imscribing.Millennium.ClinkStarkBridge.epsilonReal 2048) : ℂ) :=
    Imscribing.Millennium.StarkResolution.stark_master_closure_unconditional.2.2.1
  have hchain :=
    Imscribing.Millennium.StarkQuadraticGeneralSign.kronecker_lfunction_deriv_zero_unconditional
      4190205
      Imscribing.Millennium.StarkClassNumberField.discr_radicand_squarefree
      Imscribing.Millennium.StarkCharacterD2048.con_odd
      (by norm_num)
      Imscribing.Millennium.StarkCharacterD2048.con_mod_four
  have hclosure := stark_general_kronecker_closure package4190205 hfact4190205
    (deriv (ZMod.LFunction (StarkQuadraticGeneral.quadChar 4190205)) 0) hchain
  have hlogne : Real.log package4190205.eps ≠ 0 :=
    (Real.log_pos package4190205.heps).ne'
  have hde : (NumberField.classNumber
      Imscribing.Millennium.StarkClassNumberField.F : ℝ) = 64 := by
    have hcl : (NumberField.classNumber
        Imscribing.Millennium.StarkClassNumberField.F : ℝ) *
        Real.log package4190205.eps =
        64 * Real.log package4190205.eps := by
      have hre := congrArg Complex.re hderiv
      simp [Complex.mul_re] at hre
      have heps : Imscribing.Millennium.ClinkStarkBridge.epsilonReal 2048 =
          package4190205.eps := by
        unfold Imscribing.Millennium.ClinkStarkBridge.epsilonReal
          package4190205
        norm_num
      rw [heps] at hre
      rw [← hclosure]
      exact hre
    exact (mul_right_cancel₀ hlogne hcl)
  exact_mod_cast hde


/-- **Pell-tower realization of the package unit**: `package4190205.eps`
equals the `k = 11` Pell unit `pellUnit 11 = (2047 + √4190205)/2` of the
`2^k` tower (`StarkTower2k`), at the same index `k = 11` as the
`4^11 = 2048^2` SIC orbit cardinality. -/
theorem package_eps_eq_pellUnit_eleven :
    package4190205.eps = Imscribing.Millennium.StarkTower.pellUnit 11 := by
  rw [Imscribing.Millennium.StarkTower.pellUnit_eleven]
  unfold package4190205
    Imscribing.Millennium.ClinkStarkBridge.epsilonReal
  norm_num

#print axioms package_eps_eq_pellUnit_eleven

#print axioms RealQuadraticPackage.residue_value
#print axioms dirichlet_class_number_formula
#print axioms stark_general_kronecker_closure
#print axioms hfact4190205
#print axioms classNumber_F_eq_64
#print axioms package_eps_eq_pellUnit_eleven

end Imscribing.Millennium.StarkGeneral

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.discr_eq
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.h2
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.hD1
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.hD4
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.hdeg2
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.heps
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.hodd
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.hsq
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.nrC
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.nrR
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.regulator_eq
#print axioms Imscribing.Millennium.StarkGeneral.RealQuadraticPackage.tor2

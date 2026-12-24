/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Complex.Determinant

/-! # The basic continuous linear maps associated to `ℂ`

The continuous linear maps `Complex.reCLM` (real part), `Complex.imCLM` (imaginary part),
`Complex.conjCLE` (conjugation), and `Complex.ofRealCLM` (inclusion of `ℝ`) were introduced in
`Analysis.Complex.Basic`. This file contains a few calculations requiring more imports:
the operator norm and (for `Complex.conjCLE`) the determinant.
-/

public section

open ContinuousLinearMap

namespace Complex

/-- The determinant of `conjLIE`, as a linear map. -/
@[simp]
theorem det_conjLIE : LinearMap.det (conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 :=
#print axioms det_conjLIE
  det_conjAe

/-- The determinant of `conjLIE`, as a linear equiv. -/
@[simp]
theorem linearEquiv_det_conjLIE : LinearEquiv.det conjLIE.toLinearEquiv = -1 :=
#print axioms linearEquiv_det_conjLIE
  linearEquiv_det_conjAe

@[simp]
theorem reCLM_norm : ‖reCLM‖ = 1 :=
#print axioms reCLM_norm
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <|
    calc
      1 = ‖reCLM 1‖ := by simp
      _ ≤ ‖reCLM‖ := unit_le_opNorm _ _ (by simp)

@[simp]
theorem reCLM_enorm : ‖reCLM‖ₑ = 1 := by simp [← ofReal_norm]
#print axioms reCLM_enorm

@[simp]
theorem reCLM_nnnorm : ‖reCLM‖₊ = 1 :=
#print axioms reCLM_nnnorm
  Subtype.ext reCLM_norm

@[simp]
theorem imCLM_norm : ‖imCLM‖ = 1 :=
#print axioms imCLM_norm
  le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <|
    calc
      1 = ‖imCLM I‖ := by simp
      _ ≤ ‖imCLM‖ := unit_le_opNorm _ _ (by simp)

@[simp]
theorem imCLM_enorm : ‖imCLM‖ₑ = 1 := by simp [← ofReal_norm]
#print axioms imCLM_enorm

@[simp]
theorem imCLM_nnnorm : ‖imCLM‖₊ = 1 :=
#print axioms imCLM_nnnorm
  Subtype.ext imCLM_norm

@[simp]
theorem conjCLE_norm : ‖(conjCLE : ℂ →L[ℝ] ℂ)‖ = 1 :=
#print axioms conjCLE_norm
  conjLIE.toLinearIsometry.norm_toContinuousLinearMap

@[simp]
theorem conjCLE_enorm : ‖(conjCLE : ℂ →L[ℝ] ℂ)‖ₑ = 1 := by simp [← ofReal_norm]
#print axioms conjCLE_enorm

@[simp]
theorem conjCLE_nnorm : ‖(conjCLE : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
#print axioms conjCLE_nnorm
  Subtype.ext conjCLE_norm

@[simp]
theorem ofRealCLM_norm : ‖ofRealCLM‖ = 1 :=
#print axioms ofRealCLM_norm
  ofRealLI.norm_toContinuousLinearMap

@[simp]
theorem ofRealCLM_enorm : ‖ofRealCLM‖ₑ = 1 := by simp [← ofReal_norm]
#print axioms ofRealCLM_enorm

@[simp]
theorem ofRealCLM_nnnorm : ‖ofRealCLM‖₊ = 1 :=
#print axioms ofRealCLM_nnnorm
  Subtype.ext <| ofRealCLM_norm

end Complex

#print axioms det_conjLIE
#print axioms linearEquiv_det_conjLIE
#print axioms reCLM_norm
#print axioms reCLM_enorm
#print axioms reCLM_nnnorm
#print axioms imCLM_norm
#print axioms imCLM_enorm
#print axioms imCLM_nnnorm
#print axioms conjCLE_norm
#print axioms conjCLE_enorm
#print axioms conjCLE_nnorm
#print axioms ofRealCLM_norm
#print axioms ofRealCLM_enorm
#print axioms ofRealCLM_nnnorm

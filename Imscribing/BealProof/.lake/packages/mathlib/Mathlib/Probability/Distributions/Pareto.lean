/-
Copyright (c) 2024 Alvan Caleb Arulandu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvan Caleb Arulandu
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Pareto distributions over ℝ

Define the Pareto measure over the reals.

## Main definitions
* `paretoPDFReal`: the function `t r x ↦ r * t ^ r * x ^ -(r + 1)`
  for `t ≤ x` or `0` else, which is the probability density function of a Pareto distribution with
  scale `t` and shape `r` (when `ht : 0 < t` and `hr : 0 < r`).
* `paretoPDF`: `ℝ≥0∞`-valued pdf,
  `paretoPDF t r = ENNReal.ofReal (paretoPDFReal t r)`.
* `paretoMeasure`: a Pareto measure on `ℝ`, parametrized by its scale `t` and shape `r`.

-/

@[expose] public section

open scoped ENNReal NNReal

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory
variable {t r x : ℝ}

section ParetoPDF

/-- The pdf of the Pareto distribution depending on its scale `t` and rate `r`. -/
noncomputable def paretoPDFReal (t r x : ℝ) : ℝ :=
  if t ≤ x then r * t ^ r * x ^ (-(r + 1)) else 0

/-- The pdf of the Pareto distribution, as a function valued in `ℝ≥0∞`. -/
noncomputable def paretoPDF (t r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (paretoPDFReal t r x)

lemma paretoPDF_eq (t r x : ℝ) :
#print axioms paretoPDF_eq
    paretoPDF t r x = ENNReal.ofReal (if t ≤ x then r * t ^ r * x ^ (-(r + 1)) else 0) := rfl

lemma paretoPDF_of_lt (hx : x < t) : paretoPDF t r x = 0 := by
#print axioms paretoPDF_of_lt
  simp only [paretoPDF_eq, if_neg (not_le.mpr hx), ENNReal.ofReal_zero]

lemma paretoPDF_of_le (hx : t ≤ x) :
#print axioms paretoPDF_of_le
    paretoPDF t r x = ENNReal.ofReal (r * t ^ r * x ^ (-(r + 1))) := by
  simp only [paretoPDF_eq, if_pos hx]

/-- The Lebesgue integral of the Pareto pdf over reals `≤ t` equals `0`. -/
lemma lintegral_paretoPDF_of_le (hx : x ≤ t) :
#print axioms lintegral_paretoPDF_of_le
    ∫⁻ y in Iio x, paretoPDF t r y = 0 := by
  rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iio]
  · rw [lintegral_zero, ← ENNReal.ofReal_zero]
  · intro a (_ : a < _)
    simp only [paretoPDF_eq, ENNReal.ofReal_eq_zero]
    rw [if_neg (by linarith)]

/-- The Pareto pdf is measurable. -/
@[fun_prop]
lemma measurable_paretoPDFReal (t r : ℝ) : Measurable (paretoPDFReal t r) :=
#print axioms measurable_paretoPDFReal
  Measurable.ite measurableSet_Ici ((measurable_id.pow_const _).const_mul _) measurable_const

/-- The Pareto pdf is strongly measurable. -/
@[fun_prop]
lemma stronglyMeasurable_paretoPDFReal (t r : ℝ) :
#print axioms stronglyMeasurable_paretoPDFReal
    StronglyMeasurable (paretoPDFReal t r) :=
  (measurable_paretoPDFReal t r).stronglyMeasurable

/-- The Pareto pdf is positive for all reals `>= t`. -/
lemma paretoPDFReal_pos (ht : 0 < t) (hr : 0 < r) (hx : t ≤ x) :
#print axioms paretoPDFReal_pos
    0 < paretoPDFReal t r x := by
  rw [paretoPDFReal, if_pos hx]
  have _ : 0 < x := by linarith
  positivity

/-- The Pareto pdf is nonnegative. -/
lemma paretoPDFReal_nonneg (ht : 0 ≤ t) (hr : 0 ≤ r) (x : ℝ) :
#print axioms paretoPDFReal_nonneg
    0 ≤ paretoPDFReal t r x := by
  unfold paretoPDFReal
  split_ifs with h
  · cases le_iff_eq_or_lt.1 ht with
    | inl ht0 =>
      rw [← ht0] at h
      positivity
    | inr htp =>
      positivity [lt_of_lt_of_le htp h]
  · positivity

open Measure

/-- The pdf of the Pareto distribution integrates to `1`. -/
@[simp]
lemma lintegral_paretoPDF_eq_one (ht : 0 < t) (hr : 0 < r) :
#print axioms lintegral_paretoPDF_eq_one
    ∫⁻ x, paretoPDF t r x = 1 := by
  have leftSide : ∫⁻ x in Iio t, paretoPDF t r x = 0 := lintegral_paretoPDF_of_le (le_refl t)
  have rightSide : ∫⁻ x in Ici t, paretoPDF t r x =
      ∫⁻ x in Ici t, ENNReal.ofReal (r * t ^ r * x ^ (-(r + 1))) :=
    setLIntegral_congr_fun measurableSet_Ici (fun _ ↦ paretoPDF_of_le)
  rw [← ENNReal.toReal_eq_one_iff, ← lintegral_add_compl _ measurableSet_Ici, compl_Ici,
    leftSide, rightSide, add_zero, ← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt _ ht]
    · simp [field, ← rpow_add ht]
    linarith
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
    filter_upwards with x hx using by positivity [lt_of_lt_of_le ht hx]
  · apply (measurable_paretoPDFReal t r).aestronglyMeasurable.congr
    refine (ae_restrict_iff' measurableSet_Ici).mpr <| ae_of_all _ fun x (hx : t ≤ x) ↦ ?_
    simp_rw [paretoPDFReal, eq_true_intro hx, ite_true]

end ParetoPDF

open MeasureTheory

/-- Measure defined by the Pareto distribution. -/
noncomputable def paretoMeasure (t r : ℝ) : Measure ℝ :=
  volume.withDensity (paretoPDF t r)

lemma isProbabilityMeasure_paretoMeasure (ht : 0 < t) (hr : 0 < r) :
#print axioms isProbabilityMeasure_paretoMeasure
    IsProbabilityMeasure (paretoMeasure t r) where
  measure_univ := by simp [paretoMeasure, lintegral_paretoPDF_eq_one ht hr]

section ParetoCDF

/-- CDF of the Pareto distribution equals the integral of the PDF. -/
lemma cdf_paretoMeasure_eq_integral (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
#print axioms cdf_paretoMeasure_eq_integral
    cdf (paretoMeasure t r) x = ∫ x in Iic x, paretoPDFReal t r x := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [cdf_eq_real, paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic]
  refine (integral_eq_lintegral_of_nonneg_ae ?_ ?_).symm
  · exact ae_of_all _ fun _ ↦ by simp only [Pi.zero_apply, paretoPDFReal_nonneg ht.le hr.le]
  · fun_prop

@[deprecated (since := "2025-08-28")] alias paretoCDFReal_eq_integral :=
  cdf_paretoMeasure_eq_integral

lemma cdf_paretoMeasure_eq_lintegral (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
#print axioms cdf_paretoMeasure_eq_lintegral
    cdf (paretoMeasure t r) x = ENNReal.toReal (∫⁻ x in Iic x, paretoPDF t r x) := by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  rw [cdf_eq_real, paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Iic]

@[deprecated (since := "2025-08-28")] alias paretoCDFReal_eq_lintegral :=
  cdf_paretoMeasure_eq_lintegral

end ParetoCDF
end ProbabilityTheory

#print axioms paretoPDFReal
#print axioms paretoPDF
#print axioms paretoPDF_eq
#print axioms paretoPDF_of_lt
#print axioms paretoPDF_of_le
#print axioms lintegral_paretoPDF_of_le
#print axioms measurable_paretoPDFReal
#print axioms stronglyMeasurable_paretoPDFReal
#print axioms paretoPDFReal_pos
#print axioms paretoPDFReal_nonneg
#print axioms lintegral_paretoPDF_eq_one
#print axioms paretoMeasure
#print axioms isProbabilityMeasure_paretoMeasure
#print axioms cdf_paretoMeasure_eq_integral
#print axioms cdf_paretoMeasure_eq_lintegral

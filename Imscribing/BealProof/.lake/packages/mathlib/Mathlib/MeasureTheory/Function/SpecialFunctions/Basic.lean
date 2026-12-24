/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of real and complex functions

We show that most standard real and complex functions are measurable, notably `exp`, `cos`, `sin`,
`cosh`, `sinh`, `log`, `pow`, `arcsin`, `arccos`.

See also `MeasureTheory.Function.SpecialFunctions.Arctan` and
`MeasureTheory.Function.SpecialFunctions.Inner`, which have been split off to minimize imports.
-/

@[expose] public section

-- Guard against import creep:
assert_not_exists InnerProductSpace Real.arctan FiniteDimensional.proper

noncomputable section

open NNReal ENNReal MeasureTheory

namespace Real

variable {α : Type*} {_ : MeasurableSpace α} {f : α → ℝ} {μ : MeasureTheory.Measure α}

theorem measurable_exp : Measurable exp :=
#print axioms measurable_exp
  continuous_exp.measurable

theorem measurable_log : Measurable log :=
#print axioms measurable_log
  measurable_of_measurable_on_compl_singleton 0 <|
    Continuous.measurable <| continuousOn_iff_continuous_restrict.1 continuousOn_log

lemma measurable_of_measurable_exp (hf : Measurable (fun x ↦ exp (f x))) :
#print axioms measurable_of_measurable_exp
    Measurable f := by
  have : f = fun x ↦ log (exp (f x)) := by ext; rw [log_exp]
  rw [this]
  exact measurable_log.comp hf

lemma aemeasurable_of_aemeasurable_exp (hf : AEMeasurable (fun x ↦ exp (f x)) μ) :
#print axioms aemeasurable_of_aemeasurable_exp
    AEMeasurable f μ := by
  have : f = fun x ↦ log (exp (f x)) := by ext; rw [log_exp]
  rw [this]
  exact measurable_log.comp_aemeasurable hf

lemma aemeasurable_of_aemeasurable_exp_mul {t : ℝ}
#print axioms aemeasurable_of_aemeasurable_exp_mul
    (ht : t ≠ 0) (hf : AEMeasurable (fun x ↦ exp (t * f x)) μ) :
    AEMeasurable f μ := by
  simpa only [mul_div_cancel_left₀ _ ht]
    using (aemeasurable_of_aemeasurable_exp hf).div (aemeasurable_const (b := t))

theorem measurable_sin : Measurable sin :=
#print axioms measurable_sin
  continuous_sin.measurable

theorem measurable_cos : Measurable cos :=
#print axioms measurable_cos
  continuous_cos.measurable

theorem measurable_sinh : Measurable sinh :=
#print axioms measurable_sinh
  continuous_sinh.measurable

theorem measurable_cosh : Measurable cosh :=
#print axioms measurable_cosh
  continuous_cosh.measurable

@[fun_prop]
theorem measurable_arcsin : Measurable arcsin :=
#print axioms measurable_arcsin
  continuous_arcsin.measurable

@[fun_prop]
theorem measurable_arccos : Measurable arccos :=
#print axioms measurable_arccos
  continuous_arccos.measurable

end Real

namespace Complex

@[fun_prop]
theorem measurable_re : Measurable re :=
#print axioms measurable_re
  continuous_re.measurable

@[fun_prop]
theorem measurable_im : Measurable im :=
#print axioms measurable_im
  continuous_im.measurable

theorem measurable_ofReal : Measurable ((↑) : ℝ → ℂ) :=
#print axioms measurable_ofReal
  continuous_ofReal.measurable

theorem measurable_exp : Measurable exp :=
#print axioms measurable_exp
  continuous_exp.measurable

theorem measurable_sin : Measurable sin :=
#print axioms measurable_sin
  continuous_sin.measurable

theorem measurable_cos : Measurable cos :=
#print axioms measurable_cos
  continuous_cos.measurable

theorem measurable_sinh : Measurable sinh :=
#print axioms measurable_sinh
  continuous_sinh.measurable

theorem measurable_cosh : Measurable cosh :=
#print axioms measurable_cosh
  continuous_cosh.measurable

theorem measurable_arg : Measurable arg :=
#print axioms measurable_arg
  have A : Measurable fun x : ℂ => Real.arcsin (x.im / ‖x‖) :=
    Real.measurable_arcsin.comp (measurable_im.div measurable_norm)
  have B : Measurable fun x : ℂ => Real.arcsin ((-x).im / ‖x‖) :=
    Real.measurable_arcsin.comp ((measurable_im.comp measurable_neg).div measurable_norm)
  Measurable.ite (isClosed_le continuous_const continuous_re).measurableSet A <|
    Measurable.ite (isClosed_le continuous_const continuous_im).measurableSet (B.add_const _)
      (B.sub_const _)

theorem measurable_log : Measurable log :=
#print axioms measurable_log
  (measurable_ofReal.comp <| Real.measurable_log.comp measurable_norm).add <|
    (measurable_ofReal.comp measurable_arg).mul_const I

end Complex

section RealComposition

open Real

variable {α : Type*} {m : MeasurableSpace α} {f : α → ℝ} (hf : Measurable f)
include hf

@[fun_prop]
protected theorem Measurable.exp : Measurable fun x => Real.exp (f x) :=
#print axioms Measurable.exp
  Real.measurable_exp.comp hf

@[fun_prop]
protected theorem Measurable.log : Measurable fun x => log (f x) :=
#print axioms Measurable.log
  measurable_log.comp hf

@[fun_prop]
protected theorem Measurable.cos : Measurable fun x ↦ cos (f x) := measurable_cos.comp hf
#print axioms Measurable.cos

@[fun_prop]
protected theorem Measurable.sin : Measurable fun x ↦ sin (f x) := measurable_sin.comp hf
#print axioms Measurable.sin

@[fun_prop]
protected theorem Measurable.cosh : Measurable fun x ↦ cosh (f x) := measurable_cosh.comp hf
#print axioms Measurable.cosh

@[fun_prop]
protected theorem Measurable.sinh : Measurable fun x ↦ sinh (f x) := measurable_sinh.comp hf
#print axioms Measurable.sinh

@[fun_prop]
protected theorem Measurable.sqrt : Measurable fun x => √(f x) := continuous_sqrt.measurable.comp hf
#print axioms Measurable.sqrt

end RealComposition

section RealComposition

open Real

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℝ} (hf : AEMeasurable f μ)
include hf

@[fun_prop]
protected lemma AEMeasurable.exp : AEMeasurable (fun x ↦ exp (f x)) μ :=
#print axioms AEMeasurable.exp
  measurable_exp.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.log : AEMeasurable (fun x ↦ log (f x)) μ :=
#print axioms AEMeasurable.log
  measurable_log.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.cos : AEMeasurable (fun x ↦ cos (f x)) μ :=
#print axioms AEMeasurable.cos
  measurable_cos.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.sin : AEMeasurable (fun x ↦ sin (f x)) μ :=
#print axioms AEMeasurable.sin
  measurable_sin.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.cosh : AEMeasurable (fun x ↦ cosh (f x)) μ :=
#print axioms AEMeasurable.cosh
  measurable_cosh.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.sinh : AEMeasurable (fun x ↦ sinh (f x)) μ :=
#print axioms AEMeasurable.sinh
  measurable_sinh.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.sqrt : AEMeasurable (fun x ↦ √(f x)) μ :=
#print axioms AEMeasurable.sqrt
  continuous_sqrt.measurable.comp_aemeasurable hf

end RealComposition

section ComplexComposition

open Complex

variable {α : Type*} {m : MeasurableSpace α} {f : α → ℂ} (hf : Measurable f)
include hf

@[fun_prop]
protected theorem Measurable.cexp : Measurable fun x => Complex.exp (f x) :=
#print axioms Measurable.cexp
  Complex.measurable_exp.comp hf

@[fun_prop]
protected theorem Measurable.ccos : Measurable fun x => Complex.cos (f x) :=
#print axioms Measurable.ccos
  Complex.measurable_cos.comp hf

@[fun_prop]
protected theorem Measurable.csin : Measurable fun x => Complex.sin (f x) :=
#print axioms Measurable.csin
  Complex.measurable_sin.comp hf

@[fun_prop]
protected theorem Measurable.ccosh : Measurable fun x => Complex.cosh (f x) :=
#print axioms Measurable.ccosh
  Complex.measurable_cosh.comp hf

@[fun_prop]
protected theorem Measurable.csinh : Measurable fun x => Complex.sinh (f x) :=
#print axioms Measurable.csinh
  Complex.measurable_sinh.comp hf

@[fun_prop]
protected theorem Measurable.carg : Measurable fun x => arg (f x) :=
#print axioms Measurable.carg
  measurable_arg.comp hf

@[fun_prop]
protected theorem Measurable.clog : Measurable fun x => Complex.log (f x) :=
#print axioms Measurable.clog
  measurable_log.comp hf

end ComplexComposition

section ComplexComposition

open Complex

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℂ} (hf : AEMeasurable f μ)
include hf

@[fun_prop]
protected lemma AEMeasurable.cexp : AEMeasurable (fun x ↦ exp (f x)) μ :=
#print axioms AEMeasurable.cexp
  measurable_exp.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.ccos : AEMeasurable (fun x ↦ cos (f x)) μ :=
#print axioms AEMeasurable.ccos
  measurable_cos.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.csin : AEMeasurable (fun x ↦ sin (f x)) μ :=
#print axioms AEMeasurable.csin
  measurable_sin.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.ccosh : AEMeasurable (fun x ↦ cosh (f x)) μ :=
#print axioms AEMeasurable.ccosh
  measurable_cosh.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.csinh : AEMeasurable (fun x ↦ sinh (f x)) μ :=
#print axioms AEMeasurable.csinh
  measurable_sinh.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.carg : AEMeasurable (fun x ↦ arg (f x)) μ :=
#print axioms AEMeasurable.carg
  measurable_arg.comp_aemeasurable hf

@[fun_prop]
protected lemma AEMeasurable.clog : AEMeasurable (fun x ↦ log (f x)) μ :=
#print axioms AEMeasurable.clog
  measurable_log.comp_aemeasurable hf

end ComplexComposition

@[fun_prop]
protected theorem Measurable.complex_ofReal {α : Type*} {m : MeasurableSpace α} {f : α → ℝ}
#print axioms Measurable.complex_ofReal
    (hf : Measurable f) :
    Measurable fun x ↦ (f x : ℂ) :=
  Complex.measurable_ofReal.comp hf

@[fun_prop]
protected theorem AEMeasurable.complex_ofReal {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
#print axioms AEMeasurable.complex_ofReal
    {f : α → ℝ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun x ↦ (f x : ℂ)) μ :=
  Complex.measurable_ofReal.comp_aemeasurable hf

section PowInstances

instance Complex.hasMeasurablePow : MeasurablePow ℂ ℂ :=
  ⟨Measurable.ite (measurable_fst (measurableSet_singleton 0))
      (Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_one measurable_zero)
      (measurable_fst.clog.mul measurable_snd).cexp⟩

instance Real.hasMeasurablePow : MeasurablePow ℝ ℝ :=
  ⟨Complex.measurable_re.comp <|
      (Complex.measurable_ofReal.comp measurable_fst).pow
        (Complex.measurable_ofReal.comp measurable_snd)⟩

instance NNReal.hasMeasurablePow : MeasurablePow ℝ≥0 ℝ :=
  ⟨(measurable_fst.coe_nnreal_real.pow measurable_snd).subtype_mk⟩

instance ENNReal.hasMeasurablePow : MeasurablePow ℝ≥0∞ ℝ := by
  refine ⟨ENNReal.measurable_of_measurable_nnreal_prod ?_ ?_⟩
  · simp_rw [ENNReal.coe_rpow_def]
    refine Measurable.ite ?_ measurable_const (measurable_fst.pow measurable_snd).coe_nnreal_ennreal
    exact
      MeasurableSet.inter (measurable_fst (measurableSet_singleton 0))
        (measurable_snd measurableSet_Iio)
  · simp_rw [ENNReal.top_rpow_def]
    refine Measurable.ite measurableSet_Ioi measurable_const ?_
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

end PowInstances

#print axioms measurable_exp
#print axioms measurable_log
#print axioms measurable_of_measurable_exp
#print axioms aemeasurable_of_aemeasurable_exp
#print axioms aemeasurable_of_aemeasurable_exp_mul
#print axioms measurable_sin
#print axioms measurable_cos
#print axioms measurable_sinh
#print axioms measurable_cosh
#print axioms measurable_arcsin
#print axioms measurable_arccos
#print axioms measurable_re
#print axioms measurable_im
#print axioms measurable_ofReal
#print axioms measurable_exp
#print axioms measurable_sin
#print axioms measurable_cos
#print axioms measurable_sinh
#print axioms measurable_cosh
#print axioms measurable_arg
#print axioms measurable_log
#print axioms Measurable.exp
#print axioms Measurable.log
#print axioms Measurable.cos
#print axioms Measurable.sin
#print axioms Measurable.cosh
#print axioms Measurable.sinh
#print axioms Measurable.sqrt
#print axioms AEMeasurable.exp
#print axioms AEMeasurable.log
#print axioms AEMeasurable.cos
#print axioms AEMeasurable.sin
#print axioms AEMeasurable.cosh
#print axioms AEMeasurable.sinh
#print axioms AEMeasurable.sqrt
#print axioms Measurable.cexp
#print axioms Measurable.ccos
#print axioms Measurable.csin
#print axioms Measurable.ccosh
#print axioms Measurable.csinh
#print axioms Measurable.carg
#print axioms Measurable.clog
#print axioms AEMeasurable.cexp
#print axioms AEMeasurable.ccos
#print axioms AEMeasurable.csin
#print axioms AEMeasurable.ccosh
#print axioms AEMeasurable.csinh
#print axioms AEMeasurable.carg
#print axioms AEMeasurable.clog
#print axioms Measurable.complex_ofReal
#print axioms AEMeasurable.complex_ofReal
#print axioms Complex.hasMeasurablePow
#print axioms Real.hasMeasurablePow
#print axioms NNReal.hasMeasurablePow
#print axioms ENNReal.hasMeasurablePow

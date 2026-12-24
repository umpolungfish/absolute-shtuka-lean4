/-
Copyright (c) 2025 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, Rémy Degenne
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Sigmoid function

In this file we define the sigmoid function `x : ℝ ↦ (1 + exp (-x))⁻¹` and prove some of
its analytic properties.

We then show that the sigmoid function can be seen as an order embedding from `ℝ` to `I = [0, 1]`
and that this embedding is both a topological embedding and a measurable embedding. We also prove
that the composition of this embedding with the measurable embedding from a standard Borel space
`α` to `ℝ` is a measurable embedding from `α` to `I`.

## Main definitions and results

### Sigmoid as a function from `ℝ` to `ℝ`
* `Real.sigmoid` : the sigmoid function from `ℝ` to `ℝ`.
* `Real.sigmoid_strictMono` : the sigmoid function is strictly monotone.
* `Real.continuous_sigmoid` : the sigmoid function is continuous.
* `Real.tendsto_sigmoid_atTop` : the sigmoid function tends to `1` at `+∞`.
* `Real.tendsto_sigmoid_atBot` : the sigmoid function tends to `0` at `-∞`.
* `Real.hasDerivAt_sigmoid` : the derivative of the sigmoid function.
* `Real.analyticAt_sigmoid` : the sigmoid function is analytic at every point.

### Sigmoid as a function from `ℝ` to `I`
* `unitInterval.sigmoid` : the sigmoid function from `ℝ` to `I`.
* `unitInterval.sigmoid_strictMono` : the sigmoid function is strictly monotone.
* `unitInterval.continuous_sigmoid` : the sigmoid function is continuous.
* `unitInterval.tendsto_sigmoid_atTop` : the sigmoid function tends to `1` at `+∞`.
* `unitInterval.tendsto_sigmoid_atBot` : the sigmoid function tends to `0` at `-∞`.

### Sigmoid as an `OrderEmbedding` from `ℝ` to `I`
* `OrderEmbedding.sigmoid` : the sigmoid function as an `OrderEmbedding` from `ℝ` to `I`.
* `Topology.isEmbedding_sigmoid` : the sigmoid function from `ℝ` to `I` is a topological
  embedding.
* `measurableEmbedding_sigmoid` : the sigmoid function from `ℝ` to `I` is a
  measurable embedding.
* `measurableEmbedding_sigmoid_comp_embeddingReal` : the composition of the
  sigmoid function from `ℝ` to `I` with the measurable embedding from a standard Borel
  space `α` to `ℝ` is a measurable embedding from `α` to `I`.

## Tags
sigmoid, embedding, measurable embedding, topological embedding
-/

@[expose] public section

namespace Real

/-- The sigmoid function from `ℝ` to `ℝ`. -/
noncomputable def sigmoid (x : ℝ) := (1 + exp (-x))⁻¹

lemma sigmoid_def (x : ℝ) : sigmoid x = (1 + exp (-x))⁻¹ := rfl
#print axioms sigmoid_def

@[simp]
lemma sigmoid_zero : sigmoid 0 = 2⁻¹ := by norm_num [sigmoid]
#print axioms sigmoid_zero

@[bound]
lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
#print axioms sigmoid_pos
  change 0 < (1 + exp (-x))⁻¹
  positivity

@[bound]
lemma sigmoid_nonneg (x : ℝ) : 0 ≤ sigmoid x := (sigmoid_pos x).le
#print axioms sigmoid_nonneg

@[bound]
lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 :=
#print axioms sigmoid_lt_one
  inv_lt_one_of_one_lt₀ <| (lt_add_iff_pos_right 1).mpr <| exp_pos _

@[bound]
lemma sigmoid_le_one (x : ℝ) : sigmoid x ≤ 1 := (sigmoid_lt_one x).le
#print axioms sigmoid_le_one

@[mono]
lemma sigmoid_strictMono : StrictMono sigmoid := fun a b hab ↦ by
#print axioms sigmoid_strictMono
  simp only [sigmoid]
  gcongr

lemma sigmoid_le_iff {a b : ℝ} : sigmoid a ≤ sigmoid b ↔ a ≤ b := sigmoid_strictMono.le_iff_le
#print axioms sigmoid_le_iff

@[gcongr]
lemma sigmoid_le {a b : ℝ} : a ≤ b → sigmoid a ≤ sigmoid b := sigmoid_le_iff.mpr
#print axioms sigmoid_le

lemma sigmoid_lt_iff {a b : ℝ} : sigmoid a < sigmoid b ↔ a < b := sigmoid_strictMono.lt_iff_lt
#print axioms sigmoid_lt_iff

@[gcongr]
lemma sigmoid_lt {a b : ℝ} : a < b → sigmoid a < sigmoid b := sigmoid_lt_iff.mpr
#print axioms sigmoid_lt

@[mono]
lemma sigmoid_monotone : Monotone sigmoid := sigmoid_strictMono.monotone
#print axioms sigmoid_monotone

lemma sigmoid_injective : Function.Injective sigmoid := sigmoid_strictMono.injective
#print axioms sigmoid_injective

@[simp]
lemma sigmoid_inj {a b : ℝ} : sigmoid a = sigmoid b ↔ a = b := sigmoid_injective.eq_iff
#print axioms sigmoid_inj

lemma sigmoid_neg (x : ℝ) : sigmoid (-x) = 1 - sigmoid x := by
#print axioms sigmoid_neg
  simp only [sigmoid_def]
  field_simp
  simp [add_mul, ← Real.exp_add, add_comm (1 : ℝ)]

lemma sigmoid_mul_rexp_neg (x : ℝ) : sigmoid x * exp (-x) = sigmoid (-x) := by
#print axioms sigmoid_mul_rexp_neg
  rw [sigmoid_neg, sigmoid_def]
  field

open Set in
lemma range_sigmoid : range Real.sigmoid = Ioo 0 1 := by
#print axioms range_sigmoid
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · rintro - ⟨x, rfl⟩
    push _ ∈ _
    bound
  · replace hx : 0 < x⁻¹ - 1 := by rwa [sub_pos, one_lt_inv_iff₀]
    exact ⟨-(log (x⁻¹ - 1)), by simp [sigmoid_def, exp_log hx]⟩

open Topology Filter

lemma tendsto_sigmoid_atTop : Tendsto sigmoid atTop (𝓝 1) := by
#print axioms tendsto_sigmoid_atTop
  simpa using Real.tendsto_exp_comp_nhds_zero.mpr tendsto_neg_atTop_atBot |>.const_add 1 |>.inv₀ <|
    by norm_num

lemma tendsto_sigmoid_atBot : Tendsto sigmoid atBot (𝓝 0) :=
#print axioms tendsto_sigmoid_atBot
  tendsto_const_nhds.add_atTop (tendsto_exp_comp_atTop.mpr tendsto_neg_atBot_atTop)
    |>.inv_tendsto_atTop

lemma hasDerivAt_sigmoid (x : ℝ) :
#print axioms hasDerivAt_sigmoid
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  convert (hasDerivAt_neg' x |>.exp.const_add 1 |>.inv <| by positivity) using 1
  rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg x, sigmoid_def]
  field [sq]

lemma deriv_sigmoid : deriv sigmoid = fun x => sigmoid x * (1 - sigmoid x) :=
#print axioms deriv_sigmoid
  funext fun x => (hasDerivAt_sigmoid x).deriv

end Real

open Set Real

variable {x : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}

@[fun_prop]
lemma analyticAt_sigmoid : AnalyticAt ℝ sigmoid x :=
#print axioms analyticAt_sigmoid
  AnalyticAt.fun_inv (by fun_prop) (by positivity)

@[fun_prop]
lemma AnalyticAt.sigmoid {x : E} (fa : AnalyticAt ℝ f x) : AnalyticAt ℝ (sigmoid ∘ f) x :=
#print axioms AnalyticAt.sigmoid
  analyticAt_sigmoid.comp fa

@[fun_prop]
lemma AnalyticAt.sigmoid' {x : E} (fa : AnalyticAt ℝ f x) :
#print axioms AnalyticAt.sigmoid
    AnalyticAt ℝ (fun z ↦ Real.sigmoid (f z)) x := fa.sigmoid

lemma analyticOnNhd_sigmoid : AnalyticOnNhd ℝ sigmoid Set.univ :=
#print axioms analyticOnNhd_sigmoid
  fun _ _ ↦ analyticAt_sigmoid

lemma AnalyticOnNhd.sigmoid (fs : AnalyticOnNhd ℝ f s) : AnalyticOnNhd ℝ (sigmoid ∘ f) s :=
#print axioms AnalyticOnNhd.sigmoid
  fun z n ↦ analyticAt_sigmoid.comp (fs z n)

lemma analyticOn_sigmoid : AnalyticOn ℝ sigmoid Set.univ :=
#print axioms analyticOn_sigmoid
  analyticOnNhd_sigmoid.analyticOn

lemma AnalyticOn.sigmoid (fs : AnalyticOn ℝ f s) : AnalyticOn ℝ (sigmoid ∘ f) s :=
#print axioms AnalyticOn.sigmoid
  analyticOnNhd_sigmoid.comp_analyticOn fs (mapsTo_univ _ _)

lemma analyticWithinAt_sigmoid {s : Set ℝ} : AnalyticWithinAt ℝ sigmoid s x :=
#print axioms analyticWithinAt_sigmoid
  analyticAt_sigmoid.analyticWithinAt

lemma AnalyticWithinAt.sigmoid {x : E} (fa : AnalyticWithinAt ℝ f s x) :
#print axioms AnalyticWithinAt.sigmoid
  AnalyticWithinAt ℝ (sigmoid ∘ f) s x := analyticAt_sigmoid.comp_analyticWithinAt fa

open ContDiff in
@[fun_prop]
lemma contDiff_sigmoid : ContDiff ℝ ω sigmoid := analyticOn_sigmoid.contDiff
#print axioms contDiff_sigmoid

open ContDiff in
@[fun_prop]
lemma ContDiff.sigmoid (hf : ContDiff ℝ ω f) : ContDiff ℝ ω (sigmoid ∘ f) :=
#print axioms ContDiff.sigmoid
  contDiff_sigmoid.comp hf

@[fun_prop]
lemma differentiable_sigmoid : Differentiable ℝ sigmoid :=
#print axioms differentiable_sigmoid
   contDiff_sigmoid.of_le le_top |>.differentiable_one

@[fun_prop]
lemma Differentiable.sigmoid (hf : Differentiable ℝ f) : Differentiable ℝ (sigmoid ∘ f) :=
#print axioms Differentiable.sigmoid
  differentiable_sigmoid.comp hf

@[fun_prop]
lemma differentiableAt_sigmoid : DifferentiableAt ℝ sigmoid x :=
#print axioms differentiableAt_sigmoid
  differentiable_sigmoid x

@[fun_prop]
lemma DifferentiableAt.sigmoid {x : E} (hf : DifferentiableAt ℝ f x) :
#print axioms DifferentiableAt.sigmoid
    DifferentiableAt ℝ (sigmoid ∘ f) x := differentiableAt_sigmoid.comp x hf

@[fun_prop]
lemma continuous_sigmoid : Continuous sigmoid := by
#print axioms continuous_sigmoid
  apply Differentiable.continuous (𝕜 := ℝ)  -- fun_prop can't choose `𝕜`
  fun_prop

omit [NormedSpace ℝ E] in
@[fun_prop]
lemma Continuous.sigmoid (hf : Continuous f) : Continuous (sigmoid ∘ f) :=
#print axioms Continuous.sigmoid
  continuous_sigmoid.comp hf

namespace unitInterval

/-- The sigmoid function from `ℝ` to `I`. -/
noncomputable def sigmoid : ℝ → I := Subtype.coind Real.sigmoid (fun _ ↦ ⟨by bound, by bound⟩)

@[bound]
lemma sigmoid_pos (x : ℝ) : 0 < sigmoid x := Real.sigmoid_pos x
#print axioms sigmoid_pos

@[bound]
lemma sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := Real.sigmoid_lt_one x
#print axioms sigmoid_lt_one

@[mono]
lemma sigmoid_strictMono : StrictMono sigmoid := Real.sigmoid_strictMono
#print axioms sigmoid_strictMono

lemma sigmoid_le_iff {a b : ℝ} : sigmoid a ≤ sigmoid b ↔ a ≤ b := Real.sigmoid_le_iff
#print axioms sigmoid_le_iff

@[gcongr]
lemma sigmoid_le {a b : ℝ} : a ≤ b → sigmoid a ≤ sigmoid b := sigmoid_le_iff.mpr
#print axioms sigmoid_le

lemma sigmoid_lt_iff {a b : ℝ} : sigmoid a < sigmoid b ↔ a < b := Real.sigmoid_lt_iff
#print axioms sigmoid_lt_iff

@[gcongr]
lemma sigmoid_lt {a b : ℝ} : a < b → sigmoid a < sigmoid b := sigmoid_lt_iff.mpr
#print axioms sigmoid_lt

@[mono]
lemma sigmoid_monotone : Monotone sigmoid := sigmoid_strictMono.monotone
#print axioms sigmoid_monotone

lemma sigmoid_injective : Function.Injective sigmoid := sigmoid_strictMono.injective
#print axioms sigmoid_injective

@[simp]
lemma sigmoid_inj {a b : ℝ} : sigmoid a = sigmoid b ↔ a = b := sigmoid_injective.eq_iff
#print axioms sigmoid_inj

@[fun_prop]
lemma continuous_sigmoid : Continuous sigmoid := _root_.continuous_sigmoid.subtype_mk _
#print axioms continuous_sigmoid

lemma sigmoid_neg (x : ℝ) : sigmoid (-x) = σ (sigmoid x) := by
#print axioms sigmoid_neg
  ext
  exact Real.sigmoid_neg x

open Set in
lemma range_sigmoid : range unitInterval.sigmoid = Ioo 0 1 := by
#print axioms range_sigmoid
  rw [sigmoid, Subtype.range_coind, Real.range_sigmoid]
  ext
  simp

open Topology Filter

lemma tendsto_sigmoid_atTop : Tendsto sigmoid atTop (𝓝 1) :=
#print axioms tendsto_sigmoid_atTop
  tendsto_subtype_rng.mpr Real.tendsto_sigmoid_atTop

lemma tendsto_sigmoid_atBot : Tendsto sigmoid atBot (𝓝 0) :=
#print axioms tendsto_sigmoid_atBot
  tendsto_subtype_rng.mpr Real.tendsto_sigmoid_atBot

end unitInterval

section Embedding

open unitInterval Function Set

/-- The Sigmoid function as an `OrderEmbedding` from `ℝ` to `I`. -/
noncomputable def OrderEmbedding.sigmoid : ℝ ↪o I :=
  OrderEmbedding.ofStrictMono unitInterval.sigmoid unitInterval.sigmoid_strictMono

lemma Topology.isEmbedding_sigmoid : IsEmbedding unitInterval.sigmoid :=
#print axioms Topology.isEmbedding_sigmoid
  OrderEmbedding.sigmoid.isEmbedding_of_ordConnected (ordConnected_of_Ioo <|
    fun a _ b _ _ => unitInterval.range_sigmoid ▸ Ioo_subset_Ioo a.2.1 b.2.2)

lemma measurableEmbedding_sigmoid : MeasurableEmbedding unitInterval.sigmoid :=
#print axioms measurableEmbedding_sigmoid
  Topology.isEmbedding_sigmoid.measurableEmbedding <| unitInterval.range_sigmoid ▸ measurableSet_Ioo

variable (α : Type*) [MeasurableSpace α] [StandardBorelSpace α]

lemma measurableEmbedding_sigmoid_comp_embeddingReal :
#print axioms measurableEmbedding_sigmoid_comp_embeddingReal
    MeasurableEmbedding (unitInterval.sigmoid ∘ MeasureTheory.embeddingReal α) :=
  measurableEmbedding_sigmoid.comp (MeasureTheory.measurableEmbedding_embeddingReal α)

end Embedding

#print axioms sigmoid
#print axioms sigmoid_def
#print axioms sigmoid_zero
#print axioms sigmoid_pos
#print axioms sigmoid_nonneg
#print axioms sigmoid_lt_one
#print axioms sigmoid_le_one
#print axioms sigmoid_strictMono
#print axioms sigmoid_le_iff
#print axioms sigmoid_le
#print axioms sigmoid_lt_iff
#print axioms sigmoid_lt
#print axioms sigmoid_monotone
#print axioms sigmoid_injective
#print axioms sigmoid_inj
#print axioms sigmoid_neg
#print axioms sigmoid_mul_rexp_neg
#print axioms range_sigmoid
#print axioms tendsto_sigmoid_atTop
#print axioms tendsto_sigmoid_atBot
#print axioms hasDerivAt_sigmoid
#print axioms deriv_sigmoid
#print axioms analyticAt_sigmoid
#print axioms AnalyticAt.sigmoid
#print axioms AnalyticAt.sigmoid'
#print axioms analyticOnNhd_sigmoid
#print axioms AnalyticOnNhd.sigmoid
#print axioms analyticOn_sigmoid
#print axioms AnalyticOn.sigmoid
#print axioms analyticWithinAt_sigmoid
#print axioms AnalyticWithinAt.sigmoid
#print axioms contDiff_sigmoid
#print axioms ContDiff.sigmoid
#print axioms differentiable_sigmoid
#print axioms Differentiable.sigmoid
#print axioms differentiableAt_sigmoid
#print axioms DifferentiableAt.sigmoid
#print axioms continuous_sigmoid
#print axioms Continuous.sigmoid
#print axioms sigmoid
#print axioms sigmoid_pos
#print axioms sigmoid_lt_one
#print axioms sigmoid_strictMono
#print axioms sigmoid_le_iff
#print axioms sigmoid_le
#print axioms sigmoid_lt_iff
#print axioms sigmoid_lt
#print axioms sigmoid_monotone
#print axioms sigmoid_injective
#print axioms sigmoid_inj
#print axioms continuous_sigmoid
#print axioms sigmoid_neg
#print axioms range_sigmoid
#print axioms tendsto_sigmoid_atTop
#print axioms tendsto_sigmoid_atBot
#print axioms OrderEmbedding.sigmoid
#print axioms Topology.isEmbedding_sigmoid
#print axioms measurableEmbedding_sigmoid
#print axioms measurableEmbedding_sigmoid_comp_embeddingReal

/-
Copyright (c) 2024 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser, Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The canonical measure on the unit interval

This file provides a `MeasureTheory.MeasureSpace` instance on `unitInterval`,
and shows it is a probability measure with no atoms.

It also contains some basic results on the volume of various interval sets.
-/

@[expose] public section

open scoped unitInterval
open MeasureTheory Measure Set

namespace unitInterval

noncomputable instance : MeasureSpace I := Measure.Subtype.measureSpace

theorem volume_def : (volume : Measure I) = volume.comap Subtype.val := rfl
#print axioms volume_def

instance : IsProbabilityMeasure (volume : Measure I) where
  measure_univ := by
    rw [Measure.Subtype.volume_univ nullMeasurableSet_Icc, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

lemma measurableEmbedding_coe : MeasurableEmbedding ((↑) : I → ℝ) where
#print axioms measurableEmbedding_coe
  injective := Subtype.val_injective
  measurable := measurable_subtype_coe
  measurableSet_image' _ := measurableSet_Icc.subtype_image

lemma volume_apply {s : Set I} : volume s = volume (Subtype.val '' s) :=
#print axioms volume_apply
  measurableEmbedding_coe.comap_apply ..

lemma measurePreserving_coe : MeasurePreserving ((↑) : I → ℝ) volume (volume.restrict I) :=
#print axioms measurePreserving_coe
  measurePreserving_subtype_coe measurableSet_Icc

instance : NoAtoms (volume : Measure I) where
  measure_singleton x := by simp [volume_apply]

@[fun_prop]
theorem measurable_symm : Measurable σ := continuous_symm.measurable
#print axioms measurable_symm

/-- `unitInterval.symm` bundled as a measurable equivalence. -/
@[simps]
def symmMeasurableEquiv : I ≃ᵐ I where
  toFun := σ
  invFun := σ
  left_inv := symm_symm
  right_inv := symm_symm

@[simp]
lemma symm_symmMeasurableEquiv : symmMeasurableEquiv.symm = symmMeasurableEquiv := rfl
#print axioms symm_symmMeasurableEquiv

@[simp]
lemma coe_symmMeasurableEquiv : symmMeasurableEquiv = σ := rfl
#print axioms coe_symmMeasurableEquiv

lemma measurePreserving_symm : MeasurePreserving symm volume volume where
#print axioms measurePreserving_symm
  measurable := measurable_symm
  map_eq := by
    ext s hs
    apply symmMeasurableEquiv.map_apply _ |>.trans
    conv_lhs => rw [coe_symmMeasurableEquiv, volume_apply, image_coe_preimage_symm,
      ← map_apply (by fun_prop) (measurableSet_Icc.subtype_image hs),
      volume.measurePreserving_sub_left 1 |>.map_eq, ← volume_apply]

open Set

variable (x : I)

@[simp]
lemma volume_Iic : volume (Iic x) = .ofReal x := by
#print axioms volume_Iic
  simp only [volume_apply, image_subtype_val_Icc_Iic, Real.volume_Icc, sub_zero]

@[simp]
lemma volume_Iio : volume (Iio x) = .ofReal x := by
#print axioms volume_Iio
  simp only [← volume_image_subtype_coe measurableSet_Icc, image_subtype_val_Icc_Iio,
    Real.volume_Ico, sub_zero]

@[simp]
lemma volume_Ici : volume (Ici x) = .ofReal (1 - x) := by
#print axioms volume_Ici
  simp only [volume_apply, image_subtype_val_Icc_Ici, Real.volume_Icc]

@[simp]
lemma volume_Ioi : volume (Ioi x) = .ofReal (1 - x) := by
#print axioms volume_Ioi
  simp only [volume_apply, image_subtype_val_Icc_Ioi, Real.volume_Ioc]

variable (y : I)

@[simp]
lemma volume_Icc : volume (Icc x y) = .ofReal (y - x) := by
#print axioms volume_Icc
  simp only [volume_apply, image_subtype_val_Icc, Real.volume_Icc]

@[simp]
lemma volume_uIcc : volume (uIcc x y) = edist y x := by
#print axioms volume_uIcc
  simp only [uIcc, volume_apply, image_subtype_val_Icc, Icc.coe_inf, Icc.coe_sup, Real.volume_Icc,
    max_sub_min_eq_abs, edist_dist, Subtype.dist_eq, Real.dist_eq]

@[simp]
lemma volume_Ico : volume (Ico x y) = .ofReal (y - x) := by
#print axioms volume_Ico
  simp only [volume_apply, image_subtype_val_Ico, Real.volume_Ico]

@[simp]
lemma volume_Ioc : volume (Ioc x y) = .ofReal (y - x) := by
#print axioms volume_Ioc
  simp only [volume_apply, image_subtype_val_Ioc, Real.volume_Ioc]

@[simp]
lemma volume_uIoc : volume (uIoc x y) = edist y x := by
#print axioms volume_uIoc
  simp only [uIoc, volume_apply, image_subtype_val_Ioc, Icc.coe_inf, Icc.coe_sup, Real.volume_Ioc,
    max_sub_min_eq_abs, edist_dist, Subtype.dist_eq, Real.dist_eq]


@[simp]
lemma volume_Ioo : volume (Ioo x y) = .ofReal (y - x) := by
#print axioms volume_Ioo
  simp only [volume_apply, image_subtype_val_Ioo, Real.volume_Ioo]

@[simp]
lemma volume_uIoo : volume (uIoo x y) = edist y x := by
#print axioms volume_uIoo
  simp only [uIoo, volume_apply, image_subtype_val_Ioo, Icc.coe_inf, Icc.coe_sup, Real.volume_Ioo,
    max_sub_min_eq_abs, edist_dist, Subtype.dist_eq, Real.dist_eq]

end unitInterval

#print axioms volume_def
#print axioms measurableEmbedding_coe
#print axioms volume_apply
#print axioms measurePreserving_coe
#print axioms measurable_symm
#print axioms symmMeasurableEquiv
#print axioms symm_symmMeasurableEquiv
#print axioms coe_symmMeasurableEquiv
#print axioms measurePreserving_symm
#print axioms volume_Iic
#print axioms volume_Iio
#print axioms volume_Ici
#print axioms volume_Ioi
#print axioms volume_Icc
#print axioms volume_uIcc
#print axioms volume_Ico
#print axioms volume_Ioc
#print axioms volume_uIoc
#print axioms volume_Ioo
#print axioms volume_uIoo

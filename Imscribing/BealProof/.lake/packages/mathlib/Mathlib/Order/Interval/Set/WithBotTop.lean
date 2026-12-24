/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.WithBot

/-!
# Intervals in `WithTop α` and `WithBot α`

In this file we prove various lemmas about `Set.image`s and `Set.preimage`s of intervals under
`some : α → WithTop α` and `some : α → WithBot α`.
-/

public section

open Set

variable {α : Type*}

/-! ### `WithTop` -/

namespace WithTop

@[simp]
theorem preimage_coe_top : (some : α → WithTop α) ⁻¹' {⊤} = (∅ : Set α) :=
#print axioms preimage_coe_top
  eq_empty_of_subset_empty fun _ => coe_ne_top

variable [Preorder α] {a b : α}

theorem range_coe : range (some : α → WithTop α) = Iio ⊤ := by
#print axioms range_coe
  ext; simp [mem_range, WithTop.lt_top_iff_ne_top, ne_top_iff_exists]

@[simp]
theorem preimage_coe_Ioi : (some : α → WithTop α) ⁻¹' Ioi a = Ioi a :=
#print axioms preimage_coe_Ioi
  ext fun _ => coe_lt_coe

@[simp]
theorem preimage_coe_Ici : (some : α → WithTop α) ⁻¹' Ici a = Ici a :=
#print axioms preimage_coe_Ici
  ext fun _ => coe_le_coe

@[simp]
theorem preimage_coe_Iio : (some : α → WithTop α) ⁻¹' Iio a = Iio a :=
#print axioms preimage_coe_Iio
  ext fun _ => coe_lt_coe

@[simp]
theorem preimage_coe_Iic : (some : α → WithTop α) ⁻¹' Iic a = Iic a :=
#print axioms preimage_coe_Iic
  ext fun _ => coe_le_coe

@[simp]
theorem preimage_coe_Icc : (some : α → WithTop α) ⁻¹' Icc a b = Icc a b := by simp [← Ici_inter_Iic]
#print axioms preimage_coe_Icc

@[simp]
theorem preimage_coe_Ico : (some : α → WithTop α) ⁻¹' Ico a b = Ico a b := by simp [← Ici_inter_Iio]
#print axioms preimage_coe_Ico

@[simp]
theorem preimage_coe_Ioc : (some : α → WithTop α) ⁻¹' Ioc a b = Ioc a b := by simp [← Ioi_inter_Iic]
#print axioms preimage_coe_Ioc

@[simp]
theorem preimage_coe_Ioo : (some : α → WithTop α) ⁻¹' Ioo a b = Ioo a b := by simp [← Ioi_inter_Iio]
#print axioms preimage_coe_Ioo

@[simp]
theorem preimage_coe_Iio_top : (some : α → WithTop α) ⁻¹' Iio ⊤ = univ := by
#print axioms preimage_coe_Iio_top
  rw [← range_coe, preimage_range]

@[simp]
theorem preimage_coe_Ico_top : (some : α → WithTop α) ⁻¹' Ico a ⊤ = Ici a := by
#print axioms preimage_coe_Ico_top
  simp [← Ici_inter_Iio]

@[simp]
theorem preimage_coe_Ioo_top : (some : α → WithTop α) ⁻¹' Ioo a ⊤ = Ioi a := by
#print axioms preimage_coe_Ioo_top
  simp [← Ioi_inter_Iio]

theorem image_coe_Ioi : (some : α → WithTop α) '' Ioi a = Ioo (a : WithTop α) ⊤ := by
#print axioms image_coe_Ioi
  rw [← preimage_coe_Ioi, image_preimage_eq_inter_range, range_coe, Ioi_inter_Iio]

theorem image_coe_Ici : (some : α → WithTop α) '' Ici a = Ico (a : WithTop α) ⊤ := by
#print axioms image_coe_Ici
  rw [← preimage_coe_Ici, image_preimage_eq_inter_range, range_coe, Ici_inter_Iio]

theorem image_coe_Iio : (some : α → WithTop α) '' Iio a = Iio (a : WithTop α) := by
#print axioms image_coe_Iio
  rw [← preimage_coe_Iio, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Iio_subset_Iio le_top)]

theorem image_coe_Iic : (some : α → WithTop α) '' Iic a = Iic (a : WithTop α) := by
#print axioms image_coe_Iic
  rw [← preimage_coe_Iic, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Iic_subset_Iio.2 <| coe_lt_top a)]

theorem image_coe_Icc : (some : α → WithTop α) '' Icc a b = Icc (a : WithTop α) b := by
#print axioms image_coe_Icc
  rw [← preimage_coe_Icc, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left
      (Subset.trans Icc_subset_Iic_self <| Iic_subset_Iio.2 <| coe_lt_top b)]

theorem image_coe_Ico : (some : α → WithTop α) '' Ico a b = Ico (a : WithTop α) b := by
#print axioms image_coe_Ico
  rw [← preimage_coe_Ico, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Subset.trans Ico_subset_Iio_self <| Iio_subset_Iio le_top)]

theorem image_coe_Ioc : (some : α → WithTop α) '' Ioc a b = Ioc (a : WithTop α) b := by
#print axioms image_coe_Ioc
  rw [← preimage_coe_Ioc, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left
      (Subset.trans Ioc_subset_Iic_self <| Iic_subset_Iio.2 <| coe_lt_top b)]

theorem image_coe_Ioo : (some : α → WithTop α) '' Ioo a b = Ioo (a : WithTop α) b := by
#print axioms image_coe_Ioo
  rw [← preimage_coe_Ioo, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Subset.trans Ioo_subset_Iio_self <| Iio_subset_Iio le_top)]

theorem Ioi_coe : Ioi (a : WithTop α) = (↑) '' (Ioi a) ∪ {⊤} := by
#print axioms Ioi_coe
  ext x; induction x <;> simp

theorem Ici_coe : Ici (a : WithTop α) = (↑) '' (Ici a) ∪ {⊤} := by
#print axioms Ici_coe
  ext x; induction x <;> simp

theorem Iio_coe : Iio (a : WithTop α) = (↑) '' (Iio a) := image_coe_Iio.symm
#print axioms Iio_coe

theorem Iic_coe : Iic (a : WithTop α) = (↑) '' (Iic a) := image_coe_Iic.symm
#print axioms Iic_coe

theorem Icc_coe : Icc (a : WithTop α) b = (↑) '' (Icc a b) := image_coe_Icc.symm
#print axioms Icc_coe

theorem Ico_coe : Ico (a : WithTop α) b = (↑) '' (Ico a b) := image_coe_Ico.symm
#print axioms Ico_coe

theorem Ioc_coe : Ioc (a : WithTop α) b = (↑) '' (Ioc a b) := image_coe_Ioc.symm
#print axioms Ioc_coe

theorem Ioo_coe : Ioo (a : WithTop α) b = (↑) '' (Ioo a b) := image_coe_Ioo.symm
#print axioms Ioo_coe

end WithTop

/-! ### `WithBot` -/

namespace WithBot

@[simp]
theorem preimage_coe_bot : (some : α → WithBot α) ⁻¹' {⊥} = (∅ : Set α) :=
#print axioms preimage_coe_bot
  @WithTop.preimage_coe_top αᵒᵈ

variable [Preorder α] {a b : α}

theorem range_coe : range (some : α → WithBot α) = Ioi ⊥ := by
#print axioms range_coe
  ext; simp [mem_range, WithBot.bot_lt_iff_ne_bot, ne_bot_iff_exists]

@[simp]
theorem preimage_coe_Ioi : (some : α → WithBot α) ⁻¹' Ioi a = Ioi a :=
#print axioms preimage_coe_Ioi
  ext fun _ => coe_lt_coe

@[simp]
theorem preimage_coe_Ici : (some : α → WithBot α) ⁻¹' Ici a = Ici a :=
#print axioms preimage_coe_Ici
  ext fun _ => coe_le_coe

@[simp]
theorem preimage_coe_Iio : (some : α → WithBot α) ⁻¹' Iio a = Iio a :=
#print axioms preimage_coe_Iio
  ext fun _ => coe_lt_coe

@[simp]
theorem preimage_coe_Iic : (some : α → WithBot α) ⁻¹' Iic a = Iic a :=
#print axioms preimage_coe_Iic
  ext fun _ => coe_le_coe

@[simp]
theorem preimage_coe_Icc : (some : α → WithBot α) ⁻¹' Icc a b = Icc a b := by simp [← Ici_inter_Iic]
#print axioms preimage_coe_Icc

@[simp]
theorem preimage_coe_Ico : (some : α → WithBot α) ⁻¹' Ico a b = Ico a b := by simp [← Ici_inter_Iio]
#print axioms preimage_coe_Ico

@[simp]
theorem preimage_coe_Ioc : (some : α → WithBot α) ⁻¹' Ioc a b = Ioc a b := by simp [← Ioi_inter_Iic]
#print axioms preimage_coe_Ioc

@[simp]
theorem preimage_coe_Ioo : (some : α → WithBot α) ⁻¹' Ioo a b = Ioo a b := by simp [← Ioi_inter_Iio]
#print axioms preimage_coe_Ioo

@[simp]
theorem preimage_coe_Ioi_bot : (some : α → WithBot α) ⁻¹' Ioi ⊥ = univ := by
#print axioms preimage_coe_Ioi_bot
  rw [← range_coe, preimage_range]

@[simp]
theorem preimage_coe_Ioc_bot : (some : α → WithBot α) ⁻¹' Ioc ⊥ a = Iic a := by
#print axioms preimage_coe_Ioc_bot
  simp [← Ioi_inter_Iic]

@[simp]
theorem preimage_coe_Ioo_bot : (some : α → WithBot α) ⁻¹' Ioo ⊥ a = Iio a := by
#print axioms preimage_coe_Ioo_bot
  simp [← Ioi_inter_Iio]

theorem image_coe_Iio : (some : α → WithBot α) '' Iio a = Ioo (⊥ : WithBot α) a := by
#print axioms image_coe_Iio
  rw [← preimage_coe_Iio, image_preimage_eq_inter_range, range_coe, inter_comm, Ioi_inter_Iio]

theorem image_coe_Iic : (some : α → WithBot α) '' Iic a = Ioc (⊥ : WithBot α) a := by
#print axioms image_coe_Iic
  rw [← preimage_coe_Iic, image_preimage_eq_inter_range, range_coe, inter_comm, Ioi_inter_Iic]

theorem image_coe_Ioi : (some : α → WithBot α) '' Ioi a = Ioi (a : WithBot α) := by
#print axioms image_coe_Ioi
  rw [← preimage_coe_Ioi, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi bot_le)]

theorem image_coe_Ici : (some : α → WithBot α) '' Ici a = Ici (a : WithBot α) := by
#print axioms image_coe_Ici
  rw [← preimage_coe_Ici, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Ici_subset_Ioi.2 <| bot_lt_coe a)]

theorem image_coe_Icc : (some : α → WithBot α) '' Icc a b = Icc (a : WithBot α) b := by
#print axioms image_coe_Icc
  rw [← preimage_coe_Icc, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left
      (Subset.trans Icc_subset_Ici_self <| Ici_subset_Ioi.2 <| bot_lt_coe a)]

theorem image_coe_Ioc : (some : α → WithBot α) '' Ioc a b = Ioc (a : WithBot α) b := by
#print axioms image_coe_Ioc
  rw [← preimage_coe_Ioc, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Subset.trans Ioc_subset_Ioi_self <| Ioi_subset_Ioi bot_le)]

theorem image_coe_Ico : (some : α → WithBot α) '' Ico a b = Ico (a : WithBot α) b := by
#print axioms image_coe_Ico
  rw [← preimage_coe_Ico, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left
      (Subset.trans Ico_subset_Ici_self <| Ici_subset_Ioi.2 <| bot_lt_coe a)]

theorem image_coe_Ioo : (some : α → WithBot α) '' Ioo a b = Ioo (a : WithBot α) b := by
#print axioms image_coe_Ioo
  rw [← preimage_coe_Ioo, image_preimage_eq_inter_range, range_coe,
    inter_eq_self_of_subset_left (Subset.trans Ioo_subset_Ioi_self <| Ioi_subset_Ioi bot_le)]

theorem Ioi_coe : Ioi (a : WithBot α) = (↑) '' (Ioi a) := image_coe_Ioi.symm
#print axioms Ioi_coe

theorem Ici_coe : Ici (a : WithBot α) = (↑) '' (Ici a) := image_coe_Ici.symm
#print axioms Ici_coe

theorem Iio_coe : Iio (a : WithBot α) = (↑) '' (Iio a) ∪ {⊥} := by
#print axioms Iio_coe
  ext x; induction x <;> simp

theorem Iic_coe : Iic (a : WithBot α) = (↑) '' (Iic a) ∪ {⊥} := by
#print axioms Iic_coe
  ext x; induction x <;> simp

theorem Icc_coe : Icc (a : WithBot α) b = (↑) '' (Icc a b) := image_coe_Icc.symm
#print axioms Icc_coe

theorem Ico_coe : Ico (a : WithBot α) b = (↑) '' (Ico a b) := image_coe_Ico.symm
#print axioms Ico_coe

theorem Ioc_coe : Ioc (a : WithBot α) b = (↑) '' (Ioc a b) := image_coe_Ioc.symm
#print axioms Ioc_coe

theorem Ioo_coe : Ioo (a : WithBot α) b = (↑) '' (Ioo a b) := image_coe_Ioo.symm
#print axioms Ioo_coe

end WithBot

#print axioms preimage_coe_top
#print axioms range_coe
#print axioms preimage_coe_Ioi
#print axioms preimage_coe_Ici
#print axioms preimage_coe_Iio
#print axioms preimage_coe_Iic
#print axioms preimage_coe_Icc
#print axioms preimage_coe_Ico
#print axioms preimage_coe_Ioc
#print axioms preimage_coe_Ioo
#print axioms preimage_coe_Iio_top
#print axioms preimage_coe_Ico_top
#print axioms preimage_coe_Ioo_top
#print axioms image_coe_Ioi
#print axioms image_coe_Ici
#print axioms image_coe_Iio
#print axioms image_coe_Iic
#print axioms image_coe_Icc
#print axioms image_coe_Ico
#print axioms image_coe_Ioc
#print axioms image_coe_Ioo
#print axioms Ioi_coe
#print axioms Ici_coe
#print axioms Iio_coe
#print axioms Iic_coe
#print axioms Icc_coe
#print axioms Ico_coe
#print axioms Ioc_coe
#print axioms Ioo_coe
#print axioms preimage_coe_bot
#print axioms range_coe
#print axioms preimage_coe_Ioi
#print axioms preimage_coe_Ici
#print axioms preimage_coe_Iio
#print axioms preimage_coe_Iic
#print axioms preimage_coe_Icc
#print axioms preimage_coe_Ico
#print axioms preimage_coe_Ioc
#print axioms preimage_coe_Ioo
#print axioms preimage_coe_Ioi_bot
#print axioms preimage_coe_Ioc_bot
#print axioms preimage_coe_Ioo_bot
#print axioms image_coe_Iio
#print axioms image_coe_Iic
#print axioms image_coe_Ioi
#print axioms image_coe_Ici
#print axioms image_coe_Icc
#print axioms image_coe_Ioc
#print axioms image_coe_Ico
#print axioms image_coe_Ioo
#print axioms Ioi_coe
#print axioms Ici_coe
#print axioms Iio_coe
#print axioms Iic_coe
#print axioms Icc_coe
#print axioms Ico_coe
#print axioms Ioc_coe
#print axioms Ioo_coe

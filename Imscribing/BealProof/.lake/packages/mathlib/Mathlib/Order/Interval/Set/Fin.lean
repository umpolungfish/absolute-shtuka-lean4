/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# (Pre)images of set intervals under `Fin` operations

In this file we prove basic lemmas about preimages and images of the intervals
under the following operations:

- `Fin.val`,
- `Fin.castLE` (preimages only),
- `Fin.castAdd`,
- `Fin.cast`,
- `Fin.castSucc`,
- `Fin.natAdd`,
- `Fin.addNat`,
- `Fin.succ`,
- `Fin.rev`.
-/

public section

open Function Set

namespace Fin

variable {m n : ℕ}

/-!
### (Pre)images under `Fin.val`
-/

@[simp]
theorem range_val : range ((↑) : Fin n → ℕ) = Set.Iio n := by ext; simp [Fin.exists_iff]
#print axioms range_val

@[simp] theorem preimage_val_Ici_val (i : Fin n) : (↑) ⁻¹' Ici (i : ℕ) = Ici i := rfl
@[simp] theorem preimage_val_Ioi_val (i : Fin n) : (↑) ⁻¹' Ioi (i : ℕ) = Ioi i := rfl
@[simp] theorem preimage_val_Iic_val (i : Fin n) : (↑) ⁻¹' Iic (i : ℕ) = Iic i := rfl
@[simp] theorem preimage_val_Iio_val (i : Fin n) : (↑) ⁻¹' Iio (i : ℕ) = Iio i := rfl

@[simp] theorem preimage_val_Icc_val (i j : Fin n) : (↑) ⁻¹' Icc (i : ℕ) j = Icc i j := rfl
@[simp] theorem preimage_val_Ico_val (i j : Fin n) : (↑) ⁻¹' Ico (i : ℕ) j = Ico i j := rfl
@[simp] theorem preimage_val_Ioc_val (i j : Fin n) : (↑) ⁻¹' Ioc (i : ℕ) j = Ioc i j := rfl
@[simp] theorem preimage_val_Ioo_val (i j : Fin n) : (↑) ⁻¹' Ioo (i : ℕ) j = Ioo i j := rfl
@[simp] theorem preimage_val_uIcc_val (i j : Fin n) : (↑) ⁻¹' uIcc (i : ℕ) j = uIcc i j := rfl
@[simp] theorem preimage_val_uIoc_val (i j : Fin n) : (↑) ⁻¹' uIoc (i : ℕ) j = uIoc i j := rfl
@[simp] theorem preimage_val_uIoo_val (i j : Fin n) : (↑) ⁻¹' uIoo (i : ℕ) j = uIoo i j := rfl

@[simp]
theorem image_val_Ici (i : Fin n) : (↑) '' Ici i = Ico (i : ℕ) n := by
#print axioms image_val_Ici
  rw [← preimage_val_Ici_val, image_preimage_eq_inter_range, range_val, Ici_inter_Iio]

@[simp]
theorem image_val_Iic (i : Fin n) : (↑) '' Iic i = Iic (i : ℕ) := by
#print axioms image_val_Iic
  rw [← preimage_val_Iic_val, image_preimage_eq_of_subset]
  simp [range_val]

@[simp]
theorem image_val_Ioi (i : Fin n) : (↑) '' Ioi i = Ioo (i : ℕ) n := by
#print axioms image_val_Ioi
  rw [← preimage_val_Ioi_val, image_preimage_eq_inter_range, range_val, Ioi_inter_Iio]

@[simp]
theorem image_val_Iio (i : Fin n) : (↑) '' Iio i = Iio (i : ℕ) := by
#print axioms image_val_Iio
  rw [← preimage_val_Iio_val, image_preimage_eq_inter_range, range_val, inter_eq_left]
  exact Iio_subset_Iio i.is_lt.le

@[simp]
theorem image_val_Icc (i j : Fin n) : (↑) '' Icc i j = Icc (i : ℕ) j := by
#print axioms image_val_Icc
  rw [← preimage_val_Icc_val, image_preimage_eq_inter_range, range_val, inter_eq_left]
  exact fun k hk ↦ hk.2.trans_lt j.is_lt

@[simp]
theorem image_val_Ico (i j : Fin n) : (↑) '' Ico i j = Ico (i : ℕ) j := by
#print axioms image_val_Ico
  rw [← preimage_val_Ico_val, image_preimage_eq_inter_range, range_val, inter_eq_left]
  exact fun k hk ↦ hk.2.trans j.is_lt

@[simp]
theorem image_val_Ioc (i j : Fin n) : (↑) '' Ioc i j = Ioc (i : ℕ) j := by
#print axioms image_val_Ioc
  rw [← preimage_val_Ioc_val, image_preimage_eq_inter_range, range_val, inter_eq_left]
  exact fun k hk ↦ hk.2.trans_lt j.is_lt

@[simp]
theorem image_val_Ioo (i j : Fin n) : (↑) '' Ioo i j = Ioo (i : ℕ) j := by
#print axioms image_val_Ioo
  rw [← preimage_val_Ioo_val, image_preimage_eq_inter_range, range_val, inter_eq_left]
  exact fun k hk ↦ hk.2.trans j.is_lt

@[simp] theorem image_val_uIcc (i j : Fin n) : (↑) '' uIcc i j = uIcc (i : ℕ) j := by simp [uIcc]
@[simp] theorem image_val_uIoc (i j : Fin n) : (↑) '' uIoc i j = uIoc (i : ℕ) j := by simp [uIoc]
@[simp] theorem image_val_uIoo (i j : Fin n) : (↑) '' uIoo i j = uIoo (i : ℕ) j := by simp [uIoo]

/-!
### Preimages under `Fin.castLE`
-/

@[simp]
theorem preimage_castLE_Ici_castLE (i : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Ici_castLE
    castLE h ⁻¹' Ici (castLE h i) = Ici i :=
  rfl

@[simp]
theorem preimage_castLE_Ioi_castLE (i : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Ioi_castLE
    castLE h ⁻¹' Ioi (castLE h i) = Ioi i :=
  rfl

@[simp]
theorem preimage_castLE_Iic_castLE (i : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Iic_castLE
    castLE h ⁻¹' Iic (castLE h i) = Iic i :=
  rfl

@[simp]
theorem preimage_castLE_Iio_castLE (i : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Iio_castLE
    castLE h ⁻¹' Iio (castLE h i) = Iio i :=
  rfl

@[simp]
theorem preimage_castLE_Icc_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Icc_castLE
    castLE h ⁻¹' Icc (castLE h i) (castLE h j) = Icc i j :=
  rfl

@[simp]
theorem preimage_castLE_Ico_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Ico_castLE
    castLE h ⁻¹' Ico (castLE h i) (castLE h j) = Ico i j :=
  rfl

@[simp]
theorem preimage_castLE_Ioc_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Ioc_castLE
    castLE h ⁻¹' Ioc (castLE h i) (castLE h j) = Ioc i j :=
  rfl

@[simp]
theorem preimage_castLE_Ioo_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_Ioo_castLE
    castLE h ⁻¹' Ioo (castLE h i) (castLE h j) = Ioo i j :=
  rfl

@[simp]
theorem preimage_castLE_uIcc_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_uIcc_castLE
    castLE h ⁻¹' uIcc (castLE h i) (castLE h j) = uIcc i j :=
  rfl

@[simp]
theorem preimage_castLE_uIoc_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_uIoc_castLE
    castLE h ⁻¹' uIoc (castLE h i) (castLE h j) = uIoc i j :=
  rfl

@[simp]
theorem preimage_castLE_uIoo_castLE (i j : Fin m) (h : m ≤ n) :
#print axioms preimage_castLE_uIoo_castLE
    castLE h ⁻¹' uIoo (castLE h i) (castLE h j) = uIoo i j :=
  rfl

@[simp]
theorem image_castLE_Iic (i : Fin m) (h : m ≤ n) : castLE h '' Iic i = Iic (castLE h i) :=
#print axioms image_castLE_Iic
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_Iio (i : Fin m) (h : m ≤ n) : castLE h '' Iio i = Iio (castLE h i) :=
#print axioms image_castLE_Iio
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_Icc (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_Icc
    castLE h '' Icc i j = Icc (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_Ico (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_Ico
    castLE h '' Ico i j = Ico (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_Ioc (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_Ioc
    castLE h '' Ioc i j = Ioc (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_Ioo (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_Ioo
    castLE h '' Ioo i j = Ioo (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_uIcc (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_uIcc
    castLE h '' uIcc i j = uIcc (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_uIoc (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_uIoc
    castLE h '' uIoc i j = uIoc (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

@[simp]
theorem image_castLE_uIoo (i j : Fin m) (h : m ≤ n) :
#print axioms image_castLE_uIoo
    castLE h '' uIoo i j = uIoo (castLE h i) (castLE h j) :=
  val_injective.image_injective <| by simp [image_image]

/-!
### (Pre)images under `Fin.castAdd`
-/

@[simp]
theorem range_castAdd [NeZero m] : range (castAdd m : Fin n → Fin (n + m)) = Iio (natAdd n 0) :=
#print axioms range_castAdd
  val_injective.image_injective <| by simp [← range_comp, comp_def]

@[simp]
theorem preimage_castAdd_Ici_castAdd (m) (i : Fin n) : castAdd m ⁻¹' Ici (castAdd m i) = Ici i :=
#print axioms preimage_castAdd_Ici_castAdd
  rfl

@[simp]
theorem preimage_castAdd_Ioi_castAdd (m) (i : Fin n) : castAdd m ⁻¹' Ioi (castAdd m i) = Ioi i :=
#print axioms preimage_castAdd_Ioi_castAdd
  rfl

@[simp]
theorem preimage_castAdd_Iic_castAdd (m) (i : Fin n) : castAdd m ⁻¹' Iic (castAdd m i) = Iic i :=
#print axioms preimage_castAdd_Iic_castAdd
  rfl

@[simp]
theorem preimage_castAdd_Iio_castAdd (m) (i : Fin n) : castAdd m ⁻¹' Iio (castAdd m i) = Iio i :=
#print axioms preimage_castAdd_Iio_castAdd
  rfl

@[simp]
theorem preimage_castAdd_Icc_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_Icc_castAdd
    castAdd m ⁻¹' Icc (castAdd m i) (castAdd m j) = Icc i j :=
  rfl

@[simp]
theorem preimage_castAdd_Ico_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_Ico_castAdd
    castAdd m ⁻¹' Ico (castAdd m i) (castAdd m j) = Ico i j :=
  rfl

@[simp]
theorem preimage_castAdd_Ioc_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_Ioc_castAdd
    castAdd m ⁻¹' Ioc (castAdd m i) (castAdd m j) = Ioc i j :=
  rfl

@[simp]
theorem preimage_castAdd_Ioo_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_Ioo_castAdd
    castAdd m ⁻¹' Ioo (castAdd m i) (castAdd m j) = Ioo i j :=
  rfl

@[simp]
theorem preimage_castAdd_uIcc_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_uIcc_castAdd
    castAdd m ⁻¹' uIcc (castAdd m i) (castAdd m j) = uIcc i j :=
  rfl

@[simp]
theorem preimage_castAdd_uIoc_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_uIoc_castAdd
    castAdd m ⁻¹' uIoc (castAdd m i) (castAdd m j) = uIoc i j :=
  rfl

@[simp]
theorem preimage_castAdd_uIoo_castAdd (m) (i j : Fin n) :
#print axioms preimage_castAdd_uIoo_castAdd
    castAdd m ⁻¹' uIoo (castAdd m i) (castAdd m j) = uIoo i j :=
  rfl

@[simp]
theorem image_castAdd_Ici (m) [NeZero m] (i : Fin n) :
#print axioms image_castAdd_Ici
    castAdd m '' Ici i = Ico (castAdd m i) (natAdd n 0) :=
  val_injective.image_injective <| by simp [← image_comp]

@[simp]
theorem image_castAdd_Ioi (m) [NeZero m] (i : Fin n) :
#print axioms image_castAdd_Ioi
    castAdd m '' Ioi i = Ioo (castAdd m i) (natAdd n 0) :=
  val_injective.image_injective <| by simp [← image_comp]

@[simp]
theorem image_castAdd_Iic (m) (i : Fin n) : castAdd m '' Iic i = Iic (castAdd m i) :=
#print axioms image_castAdd_Iic
  image_castLE_Iic i _

@[simp]
theorem image_castAdd_Iio (m) (i : Fin n) : castAdd m '' Iio i = Iio (castAdd m i) :=
#print axioms image_castAdd_Iio
  image_castLE_Iio ..

@[simp]
theorem image_castAdd_Icc (m) (i j : Fin n) :
#print axioms image_castAdd_Icc
    castAdd m '' Icc i j = Icc (castAdd m i) (castAdd m j) :=
  image_castLE_Icc ..

@[simp]
theorem image_castAdd_Ico (m) (i j : Fin n) :
#print axioms image_castAdd_Ico
    castAdd m '' Ico i j = Ico (castAdd m i) (castAdd m j) :=
  image_castLE_Ico ..

@[simp]
theorem image_castAdd_Ioc (m) (i j : Fin n) :
#print axioms image_castAdd_Ioc
    castAdd m '' Ioc i j = Ioc (castAdd m i) (castAdd m j) :=
  image_castLE_Ioc ..

@[simp]
theorem image_castAdd_Ioo (m) (i j : Fin n) :
#print axioms image_castAdd_Ioo
    castAdd m '' Ioo i j = Ioo (castAdd m i) (castAdd m j) :=
  image_castLE_Ioo ..

@[simp]
theorem image_castAdd_uIcc (m) (i j : Fin n) :
#print axioms image_castAdd_uIcc
    castAdd m '' uIcc i j = uIcc (castAdd m i) (castAdd m j) :=
  image_castLE_uIcc ..

@[simp]
theorem image_castAdd_uIoc (m) (i j : Fin n) :
#print axioms image_castAdd_uIoc
    castAdd m '' uIoc i j = uIoc (castAdd m i) (castAdd m j) :=
  image_castLE_uIoc ..

@[simp]
theorem image_castAdd_uIoo (m) (i j : Fin n) :
#print axioms image_castAdd_uIoo
    castAdd m '' uIoo i j = uIoo (castAdd m i) (castAdd m j) :=
  image_castLE_uIoo ..

/-!
### (Pre)images under `Fin.cast`
-/

theorem image_cast (h : m = n) (s : Set (Fin m)) : Fin.cast h '' s = Fin.cast h.symm ⁻¹' s :=
#print axioms image_cast
  (finCongr h).image_eq_preimage_symm _

@[simp]
theorem image_cast_fun (h : m = n) : image (Fin.cast h) = preimage (Fin.cast h.symm) :=
#print axioms image_cast_fun
  funext <| image_cast h

@[simp]
theorem preimage_cast_Ici (h : m = n) (i : Fin n) : .cast h ⁻¹' Ici i = Ici (i.cast h.symm) := rfl
#print axioms preimage_cast_Ici

@[simp]
theorem preimage_cast_Ioi (h : m = n) (i : Fin n) : .cast h ⁻¹' Ioi i = Ioi (i.cast h.symm) := rfl
#print axioms preimage_cast_Ioi

@[simp]
theorem preimage_cast_Iic (h : m = n) (i : Fin n) : .cast h ⁻¹' Iic i = Iic (i.cast h.symm) := rfl
#print axioms preimage_cast_Iic

@[simp]
theorem preimage_cast_Iio (h : m = n) (i : Fin n) : .cast h ⁻¹' Iio i = Iio (i.cast h.symm) := rfl
#print axioms preimage_cast_Iio

@[simp]
theorem preimage_cast_Icc (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_Icc
    .cast h ⁻¹' Icc i j = Icc (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_Ico (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_Ico
    .cast h ⁻¹' Ico i j = Ico (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_Ioc (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_Ioc
    .cast h ⁻¹' Ioc i j = Ioc (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_Ioo (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_Ioo
    .cast h ⁻¹' Ioo i j = Ioo (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_uIcc (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_uIcc
    .cast h ⁻¹' uIcc i j = uIcc (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_uIoc (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_uIoc
    .cast h ⁻¹' uIoc i j = uIoc (i.cast h.symm) (j.cast h.symm) :=
  rfl

@[simp]
theorem preimage_cast_uIoo (h : m = n) (i j : Fin n) :
#print axioms preimage_cast_uIoo
    .cast h ⁻¹' uIoo i j = uIoo (i.cast h.symm) (j.cast h.symm) :=
  rfl

/-!
### `Fin.castSucc`
-/

@[simp]
theorem preimage_castSucc_Ici_castSucc (i : Fin n) : castSucc ⁻¹' Ici i.castSucc = Ici i := rfl
#print axioms preimage_castSucc_Ici_castSucc

@[simp]
theorem preimage_castSucc_Ioi_castSucc (i : Fin n) : castSucc ⁻¹' Ioi i.castSucc = Ioi i := rfl
#print axioms preimage_castSucc_Ioi_castSucc

@[simp]
theorem preimage_castSucc_Iic_castSucc (i : Fin n) : castSucc ⁻¹' Iic i.castSucc = Iic i := rfl
#print axioms preimage_castSucc_Iic_castSucc

@[simp]
theorem preimage_castSucc_Iio_castSucc (i : Fin n) : castSucc ⁻¹' Iio i.castSucc = Iio i := rfl
#print axioms preimage_castSucc_Iio_castSucc

@[simp]
theorem preimage_castSucc_Icc_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_Icc_castSucc
    castSucc ⁻¹' Icc i.castSucc j.castSucc = Icc i j :=
  rfl

@[simp]
theorem preimage_castSucc_Ico_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_Ico_castSucc
    castSucc ⁻¹' Ico i.castSucc j.castSucc = Ico i j :=
  rfl

@[simp]
theorem preimage_castSucc_Ioc_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_Ioc_castSucc
    castSucc ⁻¹' Ioc i.castSucc j.castSucc = Ioc i j :=
  rfl

@[simp]
theorem preimage_castSucc_Ioo_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_Ioo_castSucc
    castSucc ⁻¹' Ioo i.castSucc j.castSucc = Ioo i j :=
  rfl

@[simp]
theorem preimage_castSucc_uIcc_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_uIcc_castSucc
    castSucc ⁻¹' uIcc i.castSucc j.castSucc = uIcc i j :=
  rfl

@[simp]
theorem preimage_castSucc_uIoc_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_uIoc_castSucc
    castSucc ⁻¹' uIoc i.castSucc j.castSucc = uIoc i j :=
  rfl

@[simp]
theorem preimage_castSucc_uIoo_castSucc (i j : Fin n) :
#print axioms preimage_castSucc_uIoo_castSucc
    castSucc ⁻¹' uIoo i.castSucc j.castSucc = uIoo i j :=
  rfl

@[simp]
theorem image_castSucc_Ici (i : Fin n) : castSucc '' Ici i = Ico i.castSucc (.last n) :=
#print axioms image_castSucc_Ici
  image_castAdd_Ici ..

@[simp]
theorem image_castSucc_Ioi (i : Fin n) : castSucc '' Ioi i = Ioo i.castSucc (.last n) :=
#print axioms image_castSucc_Ioi
  image_castAdd_Ioi ..

@[simp]
theorem image_castSucc_Iic (i : Fin n) : castSucc '' Iic i = Iic i.castSucc :=
#print axioms image_castSucc_Iic
  image_castAdd_Iic ..

@[simp]
theorem image_castSucc_Iio (i : Fin n) : castSucc '' Iio i = Iio i.castSucc :=
#print axioms image_castSucc_Iio
  image_castAdd_Iio ..

@[simp]
theorem image_castSucc_Icc (i j : Fin n) : castSucc '' Icc i j = Icc i.castSucc j.castSucc :=
#print axioms image_castSucc_Icc
  image_castAdd_Icc ..

@[simp]
theorem image_castSucc_Ico (i j : Fin n) : castSucc '' Ico i j = Ico i.castSucc j.castSucc :=
#print axioms image_castSucc_Ico
  image_castAdd_Ico ..

@[simp]
theorem image_castSucc_Ioc (i j : Fin n) : castSucc '' Ioc i j = Ioc i.castSucc j.castSucc :=
#print axioms image_castSucc_Ioc
  image_castAdd_Ioc ..

@[simp]
theorem image_castSucc_Ioo (i j : Fin n) : castSucc '' Ioo i j = Ioo i.castSucc j.castSucc :=
#print axioms image_castSucc_Ioo
  image_castAdd_Ioo ..

@[simp]
theorem image_castSucc_uIcc (i j : Fin n) : castSucc '' uIcc i j = uIcc i.castSucc j.castSucc :=
#print axioms image_castSucc_uIcc
  image_castAdd_uIcc ..

@[simp]
theorem image_castSucc_uIoc (i j : Fin n) : castSucc '' uIoc i j = uIoc i.castSucc j.castSucc :=
#print axioms image_castSucc_uIoc
  image_castAdd_uIoc ..

@[simp]
theorem image_castSucc_uIoo (i j : Fin n) : castSucc '' uIoo i j = uIoo i.castSucc j.castSucc :=
#print axioms image_castSucc_uIoo
  image_castAdd_uIoo ..

/-!
### `Fin.natAdd`
-/

theorem range_natAdd (m n : ℕ) : range (natAdd m : Fin n → Fin (m + n)) = {i | m ≤ i.1} := by
#print axioms range_natAdd
  ext i
  constructor
  · rintro ⟨i, rfl⟩
    apply le_coe_natAdd
  · refine fun (hi : m ≤ i) ↦ ⟨⟨i - m, by lia⟩, ?_⟩
    ext
    simp [hi]

theorem range_natAdd_eq_Ici (m n : ℕ) [NeZero n] :
#print axioms range_natAdd_eq_Ici
    range (natAdd m : Fin n → Fin (m + n)) = Ici (natAdd m 0) :=
  range_natAdd m n

theorem range_natAdd_eq_Ioi (m n : ℕ) [NeZero m] :
#print axioms range_natAdd_eq_Ioi
    range (natAdd m : Fin n → Fin (m + n)) = Ioi (castAdd n ⊤) := by
  ext ⟨_, _⟩
  simp [range_natAdd, lt_def, ← Nat.succ_le_iff, Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)]

@[simp]
theorem preimage_natAdd_Ici_natAdd (m) (i : Fin n) : natAdd m ⁻¹' Ici (natAdd m i) = Ici i := by
#print axioms preimage_natAdd_Ici_natAdd
  ext; simp

@[simp]
theorem preimage_natAdd_Ioi_natAdd (m) (i : Fin n) : natAdd m ⁻¹' Ioi (natAdd m i) = Ioi i := by
#print axioms preimage_natAdd_Ioi_natAdd
  ext; simp

@[simp]
theorem preimage_natAdd_Iic_natAdd (m) (i : Fin n) : natAdd m ⁻¹' Iic (natAdd m i) = Iic i := by
#print axioms preimage_natAdd_Iic_natAdd
  ext; simp

@[simp]
theorem preimage_natAdd_Iio_natAdd (m) (i : Fin n) : natAdd m ⁻¹' Iio (natAdd m i) = Iio i := by
#print axioms preimage_natAdd_Iio_natAdd
  ext; simp

@[simp]
theorem preimage_natAdd_Icc_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_Icc_natAdd
    natAdd m ⁻¹' Icc (natAdd m i) (natAdd m j) = Icc i j := by
  ext; simp

@[simp]
theorem preimage_natAdd_Ico_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_Ico_natAdd
    natAdd m ⁻¹' Ico (natAdd m i) (natAdd m j) = Ico i j := by
  ext; simp

@[simp]
theorem preimage_natAdd_Ioc_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_Ioc_natAdd
    natAdd m ⁻¹' Ioc (natAdd m i) (natAdd m j) = Ioc i j := by
  ext; simp

@[simp]
theorem preimage_natAdd_Ioo_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_Ioo_natAdd
    natAdd m ⁻¹' Ioo (natAdd m i) (natAdd m j) = Ioo i j := by
  ext; simp

@[simp]
theorem preimage_natAdd_uIcc_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_uIcc_natAdd
    natAdd m ⁻¹' uIcc (natAdd m i) (natAdd m j) = uIcc i j := by
  simp [uIcc, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

@[simp]
theorem preimage_natAdd_uIoc_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_uIoc_natAdd
    natAdd m ⁻¹' uIoc (natAdd m i) (natAdd m j) = uIoc i j := by
  simp [uIoc, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

@[simp]
theorem preimage_natAdd_uIoo_natAdd (m) (i j : Fin n) :
#print axioms preimage_natAdd_uIoo_natAdd
    natAdd m ⁻¹' uIoo (natAdd m i) (natAdd m j) = uIoo i j := by
  simp [uIoo, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

@[simp]
theorem image_natAdd_Ici (m) (i : Fin n) : natAdd m '' Ici i = Ici (natAdd m i) := by
#print axioms image_natAdd_Ici
  rw [← preimage_natAdd_Ici_natAdd, image_preimage_eq_of_subset]
  rw [range_natAdd]
  exact fun j hj ↦ Nat.le_trans (le_coe_natAdd ..) hj

@[simp]
theorem image_natAdd_Ioi (m) (i : Fin n) : natAdd m '' Ioi i = Ioi (natAdd m i) := by
#print axioms image_natAdd_Ioi
  rw [← preimage_natAdd_Ioi_natAdd, image_preimage_eq_of_subset]
  exact Ioi_subset_Ici_self.trans <| image_natAdd_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_natAdd_Icc (m) (i j : Fin n) :
#print axioms image_natAdd_Icc
    natAdd m '' Icc i j = Icc (natAdd m i) (natAdd m j) := by
  rw [← preimage_natAdd_Icc_natAdd, image_preimage_eq_of_subset]
  exact Icc_subset_Ici_self.trans <| image_natAdd_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_natAdd_Ico (m) (i j : Fin n) :
#print axioms image_natAdd_Ico
    natAdd m '' Ico i j = Ico (natAdd m i) (natAdd m j) := by
  rw [← preimage_natAdd_Ico_natAdd, image_preimage_eq_of_subset]
  exact Ico_subset_Ici_self.trans <| image_natAdd_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_natAdd_Ioc (m) (i j : Fin n) :
#print axioms image_natAdd_Ioc
    natAdd m '' Ioc i j = Ioc (natAdd m i) (natAdd m j) := by
  rw [← preimage_natAdd_Ioc_natAdd, image_preimage_eq_of_subset]
  exact Ioc_subset_Ioi_self.trans <| image_natAdd_Ioi m i ▸ image_subset_range _ _

@[simp]
theorem image_natAdd_Ioo (m) (i j : Fin n) :
#print axioms image_natAdd_Ioo
    natAdd m '' Ioo i j = Ioo (natAdd m i) (natAdd m j) := by
  rw [← preimage_natAdd_Ioo_natAdd, image_preimage_eq_of_subset]
  exact Ioo_subset_Ioi_self.trans <| image_natAdd_Ioi m i ▸ image_subset_range _ _

@[simp]
theorem image_natAdd_uIcc (m) (i j : Fin n) :
#print axioms image_natAdd_uIcc
    natAdd m '' uIcc i j = uIcc (natAdd m i) (natAdd m j) := by
  simp [uIcc, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

@[simp]
theorem image_natAdd_uIoc (m) (i j : Fin n) :
#print axioms image_natAdd_uIoc
    natAdd m '' uIoc i j = uIoc (natAdd m i) (natAdd m j) := by
  simp [uIoc, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

@[simp]
theorem image_natAdd_uIoo (m) (i j : Fin n) :
#print axioms image_natAdd_uIoo
    natAdd m '' uIoo i j = uIoo (natAdd m i) (natAdd m j) := by
  simp [uIoo, ← (strictMono_natAdd m).monotone.map_max, ← (strictMono_natAdd m).monotone.map_min]

/-!
### `Fin.addNat`
-/

@[simp]
theorem preimage_addNat_Ici_addNat (m) (i : Fin n) : (addNat · m) ⁻¹' Ici (i.addNat m) = Ici i := by
#print axioms preimage_addNat_Ici_addNat
  ext; simp

@[simp]
theorem preimage_addNat_Ioi_addNat (m) (i : Fin n) : (addNat · m) ⁻¹' Ioi (i.addNat m) = Ioi i := by
#print axioms preimage_addNat_Ioi_addNat
  ext; simp

@[simp]
theorem preimage_addNat_Iic_addNat (m) (i : Fin n) : (addNat · m) ⁻¹' Iic (i.addNat m) = Iic i := by
#print axioms preimage_addNat_Iic_addNat
  ext; simp

@[simp]
theorem preimage_addNat_Iio_addNat (m) (i : Fin n) : (addNat · m) ⁻¹' Iio (i.addNat m) = Iio i := by
#print axioms preimage_addNat_Iio_addNat
  ext; simp

@[simp]
theorem preimage_addNat_Icc_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_Icc_addNat
    (addNat · m) ⁻¹' Icc (i.addNat m) (j.addNat m) = Icc i j := by
  ext; simp

@[simp]
theorem preimage_addNat_Ico_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_Ico_addNat
    (addNat · m) ⁻¹' Ico (i.addNat m) (j.addNat m) = Ico i j := by
  ext; simp

@[simp]
theorem preimage_addNat_Ioc_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_Ioc_addNat
    (addNat · m) ⁻¹' Ioc (i.addNat m) (j.addNat m) = Ioc i j := by
  ext; simp

@[simp]
theorem preimage_addNat_Ioo_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_Ioo_addNat
    (addNat · m) ⁻¹' Ioo (i.addNat m) (j.addNat m) = Ioo i j := by
  ext; simp

@[simp]
theorem preimage_addNat_uIcc_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_uIcc_addNat
    (addNat · m) ⁻¹' uIcc (i.addNat m) (j.addNat m) = uIcc i j := by
  simp [uIcc, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

@[simp]
theorem preimage_addNat_uIoc_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_uIoc_addNat
    (addNat · m) ⁻¹' uIoc (i.addNat m) (j.addNat m) = uIoc i j := by
  simp [uIoc, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

@[simp]
theorem preimage_addNat_uIoo_addNat (m) (i j : Fin n) :
#print axioms preimage_addNat_uIoo_addNat
    (addNat · m) ⁻¹' uIoo (i.addNat m) (j.addNat m) = uIoo i j := by
  simp [uIoo, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

@[simp]
theorem image_addNat_Ici (m) (i : Fin n) : (addNat · m) '' Ici i = Ici (i.addNat m) := by
#print axioms image_addNat_Ici
  rw [← preimage_addNat_Ici_addNat, image_preimage_eq_of_subset]
  intro j hj
  have : (i : ℕ) + m ≤ j := hj
  refine ⟨⟨j - m, by lia⟩, ?_⟩
  simp (disch := lia)

@[simp]
theorem image_addNat_Ioi (m) (i : Fin n) : (addNat · m) '' Ioi i = Ioi (i.addNat m) := by
#print axioms image_addNat_Ioi
  rw [← preimage_addNat_Ioi_addNat, image_preimage_eq_of_subset]
  exact Ioi_subset_Ici_self.trans <| image_addNat_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_addNat_Icc (m) (i j : Fin n) :
#print axioms image_addNat_Icc
    (addNat · m) '' Icc i j = Icc (i.addNat m) (j.addNat m) := by
  rw [← preimage_addNat_Icc_addNat, image_preimage_eq_of_subset]
  exact Icc_subset_Ici_self.trans <| image_addNat_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_addNat_Ico (m) (i j : Fin n) :
#print axioms image_addNat_Ico
    (addNat · m) '' Ico i j = Ico (i.addNat m) (j.addNat m) := by
  rw [← preimage_addNat_Ico_addNat, image_preimage_eq_of_subset]
  exact Ico_subset_Ici_self.trans <| image_addNat_Ici m i ▸ image_subset_range _ _

@[simp]
theorem image_addNat_Ioc (m) (i j : Fin n) :
#print axioms image_addNat_Ioc
    (addNat · m) '' Ioc i j = Ioc (i.addNat m) (j.addNat m) := by
  rw [← preimage_addNat_Ioc_addNat, image_preimage_eq_of_subset]
  exact Ioc_subset_Ioi_self.trans <| image_addNat_Ioi m i ▸ image_subset_range _ _

@[simp]
theorem image_addNat_Ioo (m) (i j : Fin n) :
#print axioms image_addNat_Ioo
    (addNat · m) '' Ioo i j = Ioo (i.addNat m) (j.addNat m) := by
  rw [← preimage_addNat_Ioo_addNat, image_preimage_eq_of_subset]
  exact Ioo_subset_Ioi_self.trans <| image_addNat_Ioi m i ▸ image_subset_range _ _

@[simp]
theorem image_addNat_uIcc (m) (i j : Fin n) :
#print axioms image_addNat_uIcc
    (addNat · m) '' uIcc i j = uIcc (i.addNat m) (j.addNat m) := by
  simp [uIcc, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

@[simp]
theorem image_addNat_uIoc (m) (i j : Fin n) :
#print axioms image_addNat_uIoc
    (addNat · m) '' uIoc i j = uIoc (i.addNat m) (j.addNat m) := by
  simp [uIoc, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

@[simp]
theorem image_addNat_uIoo (m) (i j : Fin n) :
#print axioms image_addNat_uIoo
    (addNat · m) '' uIoo i j = uIoo (i.addNat m) (j.addNat m) := by
  simp [uIoo, ← (strictMono_addNat m).monotone.map_max, ← (strictMono_addNat m).monotone.map_min]

/-!
### `Fin.succ`
-/

@[simp]
theorem preimage_succ_Ici_succ (i : Fin n) : succ ⁻¹' Ici i.succ = Ici i :=
#print axioms preimage_succ_Ici_succ
  preimage_addNat_Ici_addNat ..

@[simp]
theorem preimage_succ_Ioi_succ (i : Fin n) : succ ⁻¹' Ioi i.succ = Ioi i :=
#print axioms preimage_succ_Ioi_succ
  preimage_addNat_Ioi_addNat ..

@[simp]
theorem preimage_succ_Iic_succ (i : Fin n) : succ ⁻¹' Iic i.succ = Iic i :=
#print axioms preimage_succ_Iic_succ
  preimage_addNat_Iic_addNat ..

@[simp]
theorem preimage_succ_Iio_succ (i : Fin n) : succ ⁻¹' Iio i.succ = Iio i :=
#print axioms preimage_succ_Iio_succ
  preimage_addNat_Iio_addNat ..

@[simp]
theorem preimage_succ_Icc_succ (i j : Fin n) : succ ⁻¹' Icc i.succ j.succ = Icc i j :=
#print axioms preimage_succ_Icc_succ
  preimage_addNat_Icc_addNat ..

@[simp]
theorem preimage_succ_Ico_succ (i j : Fin n) : succ ⁻¹' Ico i.succ j.succ = Ico i j :=
#print axioms preimage_succ_Ico_succ
  preimage_addNat_Ico_addNat ..

@[simp]
theorem preimage_succ_Ioc_succ (i j : Fin n) : succ ⁻¹' Ioc i.succ j.succ = Ioc i j :=
#print axioms preimage_succ_Ioc_succ
  preimage_addNat_Ioc_addNat ..

@[simp]
theorem preimage_succ_Ioo_succ (i j : Fin n) : succ ⁻¹' Ioo i.succ j.succ = Ioo i j :=
#print axioms preimage_succ_Ioo_succ
  preimage_addNat_Ioo_addNat ..

@[simp]
theorem preimage_succ_uIcc_succ (i j : Fin n) : succ ⁻¹' uIcc i.succ j.succ = uIcc i j :=
#print axioms preimage_succ_uIcc_succ
  preimage_addNat_uIcc_addNat ..

@[simp]
theorem preimage_succ_uIoc_succ (i j : Fin n) : succ ⁻¹' uIoc i.succ j.succ = uIoc i j :=
#print axioms preimage_succ_uIoc_succ
  preimage_addNat_uIoc_addNat ..

@[simp]
theorem preimage_succ_uIoo_succ (i j : Fin n) : succ ⁻¹' uIoo i.succ j.succ = uIoo i j :=
#print axioms preimage_succ_uIoo_succ
  preimage_addNat_uIoo_addNat ..

@[simp] theorem image_succ_Ici (i : Fin n) : succ '' Ici i = Ici i.succ := image_addNat_Ici ..
@[simp] theorem image_succ_Ioi (i : Fin n) : succ '' Ioi i = Ioi i.succ := image_addNat_Ioi ..

@[simp]
theorem image_succ_Iic (i : Fin n) : succ '' Iic i = Ioc 0 i.succ := by
#print axioms image_succ_Iic
  refine Subset.antisymm (image_subset_iff.mpr fun j hj ↦ ⟨j.succ_pos, succ_le_succ_iff.2 hj⟩) ?_
  rintro j ⟨hj₀, hj⟩
  rcases exists_succ_eq_of_ne_zero hj₀.ne' with ⟨j, rfl⟩
  exact mem_image_of_mem _ <| succ_le_succ_iff.mp hj

@[simp]
theorem image_succ_Iio (i : Fin n) : succ '' Iio i = Ioo 0 i.succ := by
#print axioms image_succ_Iio
  refine Subset.antisymm (image_subset_iff.mpr fun j hj ↦ ⟨j.succ_pos, succ_lt_succ_iff.2 hj⟩) ?_
  rintro j ⟨hj₀, hj⟩
  rcases exists_succ_eq_of_ne_zero hj₀.ne' with ⟨j, rfl⟩
  exact mem_image_of_mem _ <| succ_lt_succ_iff.mp hj

@[simp]
theorem image_succ_Icc (i j : Fin n) : succ '' Icc i j = Icc i.succ j.succ := image_addNat_Icc ..
#print axioms image_succ_Icc

@[simp]
theorem image_succ_Ico (i j : Fin n) : succ '' Ico i j = Ico i.succ j.succ := image_addNat_Ico ..
#print axioms image_succ_Ico

@[simp]
theorem image_succ_Ioc (i j : Fin n) : succ '' Ioc i j = Ioc i.succ j.succ := image_addNat_Ioc ..
#print axioms image_succ_Ioc

@[simp]
theorem image_succ_Ioo (i j : Fin n) : succ '' Ioo i j = Ioo i.succ j.succ := image_addNat_Ioo ..
#print axioms image_succ_Ioo

@[simp]
theorem image_succ_uIcc (i j : Fin n) : succ '' uIcc i j = uIcc i.succ j.succ :=
#print axioms image_succ_uIcc
  image_addNat_uIcc ..

@[simp]
theorem image_succ_uIoc (i j : Fin n) : succ '' uIoc i j = uIoc i.succ j.succ :=
#print axioms image_succ_uIoc
  image_addNat_uIoc ..

@[simp]
theorem image_succ_uIoo (i j : Fin n) : succ '' uIoo i j = uIoo i.succ j.succ :=
#print axioms image_succ_uIoo
  image_addNat_uIoo ..

/-!
### `Fin.rev`
-/

@[simp]
theorem range_rev : range (rev : Fin n → Fin n) = univ := rev_surjective.range_eq
#print axioms range_rev

theorem image_rev (s : Set (Fin n)) : rev '' s = rev ⁻¹' s := revPerm.image_eq_preimage_symm s
#print axioms image_rev

@[simp]
theorem image_rev_fun : image (@rev n) = preimage rev := funext image_rev
#print axioms image_rev_fun

@[simp]
theorem preimage_rev_Ici (i : Fin n) : rev ⁻¹' Ici i = Iic i.rev := by ext; simp [le_rev_iff]
#print axioms preimage_rev_Ici

@[simp]
theorem preimage_rev_Ioi (i : Fin n) : rev ⁻¹' Ioi i = Iio i.rev := by ext; simp [lt_rev_iff]
#print axioms preimage_rev_Ioi

@[simp]
theorem preimage_rev_Iic (i : Fin n) : rev ⁻¹' Iic i = Ici i.rev := by ext; simp [rev_le_iff]
#print axioms preimage_rev_Iic

@[simp]
theorem preimage_rev_Iio (i : Fin n) : rev ⁻¹' Iio i = Ioi i.rev := by ext; simp [rev_lt_iff]
#print axioms preimage_rev_Iio

@[simp]
theorem preimage_rev_Icc (i j : Fin n) : rev ⁻¹' Icc i j = Icc j.rev i.rev := by
#print axioms preimage_rev_Icc
  ext; simp [le_rev_iff, rev_le_iff, and_comm]

@[simp]
theorem preimage_rev_Ico (i j : Fin n) : rev ⁻¹' Ico i j = Ioc j.rev i.rev := by
#print axioms preimage_rev_Ico
  ext; simp [le_rev_iff, rev_lt_iff, and_comm]

@[simp]
theorem preimage_rev_Ioc (i j : Fin n) : rev ⁻¹' Ioc i j = Ico j.rev i.rev := by
#print axioms preimage_rev_Ioc
  ext; simp [lt_rev_iff, rev_le_iff, and_comm]

@[simp]
theorem preimage_rev_Ioo (i j : Fin n) : rev ⁻¹' Ioo i j = Ioo j.rev i.rev := by
#print axioms preimage_rev_Ioo
  ext; simp [lt_rev_iff, rev_lt_iff, and_comm]

@[simp]
theorem preimage_rev_uIcc (i j : Fin n) : rev ⁻¹' uIcc i j = uIcc i.rev j.rev := by
#print axioms preimage_rev_uIcc
  simp [uIcc, ← rev_anti.map_min, ← rev_anti.map_max]

@[simp]
theorem preimage_rev_uIoo (i j : Fin n) : rev ⁻¹' uIoo i j = uIoo i.rev j.rev := by
#print axioms preimage_rev_uIoo
  simp [uIoo, ← rev_anti.map_min, ← rev_anti.map_max]

end Fin

#print axioms range_val
#print axioms image_val_Ici
#print axioms image_val_Iic
#print axioms image_val_Ioi
#print axioms image_val_Iio
#print axioms image_val_Icc
#print axioms image_val_Ico
#print axioms image_val_Ioc
#print axioms image_val_Ioo
#print axioms preimage_castLE_Ici_castLE
#print axioms preimage_castLE_Ioi_castLE
#print axioms preimage_castLE_Iic_castLE
#print axioms preimage_castLE_Iio_castLE
#print axioms preimage_castLE_Icc_castLE
#print axioms preimage_castLE_Ico_castLE
#print axioms preimage_castLE_Ioc_castLE
#print axioms preimage_castLE_Ioo_castLE
#print axioms preimage_castLE_uIcc_castLE
#print axioms preimage_castLE_uIoc_castLE
#print axioms preimage_castLE_uIoo_castLE
#print axioms image_castLE_Iic
#print axioms image_castLE_Iio
#print axioms image_castLE_Icc
#print axioms image_castLE_Ico
#print axioms image_castLE_Ioc
#print axioms image_castLE_Ioo
#print axioms image_castLE_uIcc
#print axioms image_castLE_uIoc
#print axioms image_castLE_uIoo
#print axioms range_castAdd
#print axioms preimage_castAdd_Ici_castAdd
#print axioms preimage_castAdd_Ioi_castAdd
#print axioms preimage_castAdd_Iic_castAdd
#print axioms preimage_castAdd_Iio_castAdd
#print axioms preimage_castAdd_Icc_castAdd
#print axioms preimage_castAdd_Ico_castAdd
#print axioms preimage_castAdd_Ioc_castAdd
#print axioms preimage_castAdd_Ioo_castAdd
#print axioms preimage_castAdd_uIcc_castAdd
#print axioms preimage_castAdd_uIoc_castAdd
#print axioms preimage_castAdd_uIoo_castAdd
#print axioms image_castAdd_Ici
#print axioms image_castAdd_Ioi
#print axioms image_castAdd_Iic
#print axioms image_castAdd_Iio
#print axioms image_castAdd_Icc
#print axioms image_castAdd_Ico
#print axioms image_castAdd_Ioc
#print axioms image_castAdd_Ioo
#print axioms image_castAdd_uIcc
#print axioms image_castAdd_uIoc
#print axioms image_castAdd_uIoo
#print axioms image_cast
#print axioms image_cast_fun
#print axioms preimage_cast_Ici
#print axioms preimage_cast_Ioi
#print axioms preimage_cast_Iic
#print axioms preimage_cast_Iio
#print axioms preimage_cast_Icc
#print axioms preimage_cast_Ico
#print axioms preimage_cast_Ioc
#print axioms preimage_cast_Ioo
#print axioms preimage_cast_uIcc
#print axioms preimage_cast_uIoc
#print axioms preimage_cast_uIoo
#print axioms preimage_castSucc_Ici_castSucc
#print axioms preimage_castSucc_Ioi_castSucc
#print axioms preimage_castSucc_Iic_castSucc
#print axioms preimage_castSucc_Iio_castSucc
#print axioms preimage_castSucc_Icc_castSucc
#print axioms preimage_castSucc_Ico_castSucc
#print axioms preimage_castSucc_Ioc_castSucc
#print axioms preimage_castSucc_Ioo_castSucc
#print axioms preimage_castSucc_uIcc_castSucc
#print axioms preimage_castSucc_uIoc_castSucc
#print axioms preimage_castSucc_uIoo_castSucc
#print axioms image_castSucc_Ici
#print axioms image_castSucc_Ioi
#print axioms image_castSucc_Iic
#print axioms image_castSucc_Iio
#print axioms image_castSucc_Icc
#print axioms image_castSucc_Ico
#print axioms image_castSucc_Ioc
#print axioms image_castSucc_Ioo
#print axioms image_castSucc_uIcc
#print axioms image_castSucc_uIoc
#print axioms image_castSucc_uIoo
#print axioms range_natAdd
#print axioms range_natAdd_eq_Ici
#print axioms range_natAdd_eq_Ioi
#print axioms preimage_natAdd_Ici_natAdd
#print axioms preimage_natAdd_Ioi_natAdd
#print axioms preimage_natAdd_Iic_natAdd
#print axioms preimage_natAdd_Iio_natAdd
#print axioms preimage_natAdd_Icc_natAdd
#print axioms preimage_natAdd_Ico_natAdd
#print axioms preimage_natAdd_Ioc_natAdd
#print axioms preimage_natAdd_Ioo_natAdd
#print axioms preimage_natAdd_uIcc_natAdd
#print axioms preimage_natAdd_uIoc_natAdd
#print axioms preimage_natAdd_uIoo_natAdd
#print axioms image_natAdd_Ici
#print axioms image_natAdd_Ioi
#print axioms image_natAdd_Icc
#print axioms image_natAdd_Ico
#print axioms image_natAdd_Ioc
#print axioms image_natAdd_Ioo
#print axioms image_natAdd_uIcc
#print axioms image_natAdd_uIoc
#print axioms image_natAdd_uIoo
#print axioms preimage_addNat_Ici_addNat
#print axioms preimage_addNat_Ioi_addNat
#print axioms preimage_addNat_Iic_addNat
#print axioms preimage_addNat_Iio_addNat
#print axioms preimage_addNat_Icc_addNat
#print axioms preimage_addNat_Ico_addNat
#print axioms preimage_addNat_Ioc_addNat
#print axioms preimage_addNat_Ioo_addNat
#print axioms preimage_addNat_uIcc_addNat
#print axioms preimage_addNat_uIoc_addNat
#print axioms preimage_addNat_uIoo_addNat
#print axioms image_addNat_Ici
#print axioms image_addNat_Ioi
#print axioms image_addNat_Icc
#print axioms image_addNat_Ico
#print axioms image_addNat_Ioc
#print axioms image_addNat_Ioo
#print axioms image_addNat_uIcc
#print axioms image_addNat_uIoc
#print axioms image_addNat_uIoo
#print axioms preimage_succ_Ici_succ
#print axioms preimage_succ_Ioi_succ
#print axioms preimage_succ_Iic_succ
#print axioms preimage_succ_Iio_succ
#print axioms preimage_succ_Icc_succ
#print axioms preimage_succ_Ico_succ
#print axioms preimage_succ_Ioc_succ
#print axioms preimage_succ_Ioo_succ
#print axioms preimage_succ_uIcc_succ
#print axioms preimage_succ_uIoc_succ
#print axioms preimage_succ_uIoo_succ
#print axioms image_succ_Iic
#print axioms image_succ_Iio
#print axioms image_succ_Icc
#print axioms image_succ_Ico
#print axioms image_succ_Ioc
#print axioms image_succ_Ioo
#print axioms image_succ_uIcc
#print axioms image_succ_uIoc
#print axioms image_succ_uIoo
#print axioms range_rev
#print axioms image_rev
#print axioms image_rev_fun
#print axioms preimage_rev_Ici
#print axioms preimage_rev_Ioi
#print axioms preimage_rev_Iic
#print axioms preimage_rev_Iio
#print axioms preimage_rev_Icc
#print axioms preimage_rev_Ico
#print axioms preimage_rev_Ioc
#print axioms preimage_rev_Ioo
#print axioms preimage_rev_uIcc
#print axioms preimage_rev_uIoo

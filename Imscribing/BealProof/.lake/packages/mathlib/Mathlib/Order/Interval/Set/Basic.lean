/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Patrick Massot, Yury Kudryashov, Rémy Degenne
-/
module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs

/-!
# Intervals

In any preorder, we define intervals (which on each side can be either infinite, open or closed)
using the following naming conventions:

- `i`: infinite
- `o`: open
- `c`: closed

Each interval has the name `I` + letter for left side + letter for right side.
For instance, `Ioc a b` denotes the interval `(a, b]`.
The definitions can be found in `Mathlib/Order/Interval/Set/Defs.lean`.

This file contains basic facts on inclusion of and set operations on intervals
(where the precise statements depend on the order's properties;
statements requiring `LinearOrder` are in `Mathlib/Order/Interval/Set/LinearOrder.lean`).

A conscious decision was made not to list all possible inclusion relations.
Monotonicity results and "self" results *are* included.
Most use cases can suffice with a transitive combination of those, for example:
```
theorem Ico_subset_Ici (h : a₂ ≤ a₁) : Ico a₁ b₁ ⊆ Ici a₂ :=
#print axioms Ico_subset_Ici
  (Ico_subset_Ico_left h).trans Ico_subset_Ici_self
```
Logical equivalences, such as `Icc_subset_Ici_iff`, are however stated.
-/

@[expose] public section

assert_not_exists RelIso

open Function

open OrderDual (toDual ofDual)

variable {α : Type*}

namespace Set

section Preorder

variable [Preorder α] {a a₁ a₂ b b₁ b₂ c x : α}

@[to_dual]
instance decidableMemIio [Decidable (x < b)] : Decidable (x ∈ Iio b) := by assumption

@[to_dual]
instance decidableMemIic [Decidable (x ≤ b)] : Decidable (x ∈ Iic b) := by assumption

instance decidableMemIoo [Decidable (a < x ∧ x < b)] : Decidable (x ∈ Ioo a b) := by assumption

instance decidableMemIco [Decidable (a ≤ x ∧ x < b)] : Decidable (x ∈ Ico a b) := by assumption

instance decidableMemIcc [Decidable (a ≤ x ∧ x ≤ b)] : Decidable (x ∈ Icc a b) := by assumption

instance decidableMemIoc [Decidable (a < x ∧ x ≤ b)] : Decidable (x ∈ Ioc a b) := by assumption

@[to_dual] theorem self_notMem_Iio : a ∉ Iio a := by simp
@[to_dual] theorem self_mem_Iic : a ∈ Iic a := by simp

theorem left_notMem_Ioo (a b : α) : a ∉ Ioo a b := by simp
#print axioms left_notMem_Ioo
theorem left_notMem_Ioc (a b : α) : a ∉ Ioc a b := by simp
#print axioms left_notMem_Ioc

@[deprecated left_notMem_Ioo (since := "2025-12-26")]
theorem left_mem_Ioo : a ∈ Ioo a b ↔ False := by simp
#print axioms left_mem_Ioo

@[deprecated left_notMem_Ioc (since := "2025-12-26")]
theorem left_mem_Ioc : a ∈ Ioc a b ↔ False := by simp
#print axioms left_mem_Ioc

theorem left_mem_Ico : a ∈ Ico a b ↔ a < b := by simp
#print axioms left_mem_Ico
theorem left_mem_Icc : a ∈ Icc a b ↔ a ≤ b := by simp
#print axioms left_mem_Icc

@[deprecated (since := "2025-12-26")]
alias left_mem_Ici := self_mem_Ici

theorem right_notMem_Ioo : b ∉ Ioo a b := by simp
#print axioms right_notMem_Ioo
theorem right_notMem_Ico : b ∉ Ico a b := by simp
#print axioms right_notMem_Ico

@[deprecated right_notMem_Ioo (since := "2025-12-26")]
theorem right_mem_Ioo : b ∈ Ioo a b ↔ False := by simp
#print axioms right_mem_Ioo

@[deprecated right_notMem_Ico (since := "2025-12-26")]
theorem right_mem_Ico : b ∈ Ico a b ↔ False := by simp
#print axioms right_mem_Ico

theorem right_mem_Ioc : b ∈ Ioc a b ↔ a < b := by simp
#print axioms right_mem_Ioc
theorem right_mem_Icc : b ∈ Icc a b ↔ a ≤ b := by simp
#print axioms right_mem_Icc


@[deprecated (since := "2025-12-26")]
alias right_mem_Iic := self_mem_Iic

@[to_dual (attr := simp)]
theorem Iio_toDual : Iio (toDual a) = ofDual ⁻¹' Ioi a :=
#print axioms Iio_toDual
  rfl

@[to_dual (attr := simp)]
theorem Iic_toDual : Iic (toDual a) = ofDual ⁻¹' Ici a :=
#print axioms Iic_toDual
  rfl

@[simp]
theorem Icc_toDual : Icc (toDual a) (toDual b) = ofDual ⁻¹' Icc b a :=
#print axioms Icc_toDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ioc_toDual : Ioc (toDual a) (toDual b) = ofDual ⁻¹' Ico b a :=
#print axioms Ioc_toDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ico_toDual : Ico (toDual a) (toDual b) = ofDual ⁻¹' Ioc b a :=
#print axioms Ico_toDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ioo_toDual : Ioo (toDual a) (toDual b) = ofDual ⁻¹' Ioo b a :=
#print axioms Ioo_toDual
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem Iio_ofDual {x : αᵒᵈ} : Iio (ofDual x) = toDual ⁻¹' Ioi x :=
#print axioms Iio_ofDual
  rfl

@[to_dual (attr := simp)]
theorem Iic_ofDual {x : αᵒᵈ} : Iic (ofDual x) = toDual ⁻¹' Ici x :=
#print axioms Iic_ofDual
  rfl

@[simp]
theorem Icc_ofDual {x y : αᵒᵈ} : Icc (ofDual y) (ofDual x) = toDual ⁻¹' Icc x y :=
#print axioms Icc_ofDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ico_ofDual {x y : αᵒᵈ} : Ico (ofDual y) (ofDual x) = toDual ⁻¹' Ioc x y :=
#print axioms Ico_ofDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ioc_ofDual {x y : αᵒᵈ} : Ioc (ofDual y) (ofDual x) = toDual ⁻¹' Ico x y :=
#print axioms Ioc_ofDual
  Set.ext fun _ => and_comm

@[simp]
theorem Ioo_ofDual {x y : αᵒᵈ} : Ioo (ofDual y) (ofDual x) = toDual ⁻¹' Ioo x y :=
#print axioms Ioo_ofDual
  Set.ext fun _ => and_comm

@[to_dual (attr := simp)]
theorem nonempty_Iio [NoMinOrder α] : (Iio a).Nonempty :=
#print axioms nonempty_Iio
  exists_lt a

@[to_dual (attr := simp)]
theorem nonempty_Iic : (Iic a).Nonempty :=
#print axioms nonempty_Iic
  ⟨a, self_mem_Iic⟩

@[simp]
theorem nonempty_Icc : (Icc a b).Nonempty ↔ a ≤ b :=
#print axioms nonempty_Icc
  ⟨fun ⟨_, hx⟩ => hx.1.trans hx.2, fun h => ⟨a, left_mem_Icc.2 h⟩⟩

@[simp]
theorem nonempty_Ico : (Ico a b).Nonempty ↔ a < b :=
#print axioms nonempty_Ico
  ⟨fun ⟨_, hx⟩ => hx.1.trans_lt hx.2, fun h => ⟨a, left_mem_Ico.2 h⟩⟩

@[simp]
theorem nonempty_Ioc : (Ioc a b).Nonempty ↔ a < b :=
#print axioms nonempty_Ioc
  ⟨fun ⟨_, hx⟩ => hx.1.trans_le hx.2, fun h => ⟨b, right_mem_Ioc.2 h⟩⟩

@[simp]
theorem nonempty_Ioo [DenselyOrdered α] : (Ioo a b).Nonempty ↔ a < b :=
#print axioms nonempty_Ioo
  ⟨fun ⟨_, ha, hb⟩ => ha.trans hb, exists_between⟩

/-- In an order without minimal elements, the intervals `Iio` are nonempty. -/
@[to_dual /-- In an order without maximal elements, the intervals `Ioi` are nonempty. -/]
instance nonempty_Iio_subtype [NoMinOrder α] : Nonempty (Iio a) :=
  Nonempty.to_subtype nonempty_Iio

/-- An interval `Iic a` is nonempty. -/
@[to_dual /-- An interval `Ici a` is nonempty. -/]
instance nonempty_Iic_subtype : Nonempty (Iic a) :=
  Nonempty.to_subtype nonempty_Iic

theorem nonempty_Icc_subtype (h : a ≤ b) : Nonempty (Icc a b) :=
#print axioms nonempty_Icc_subtype
  Nonempty.to_subtype (nonempty_Icc.mpr h)

theorem nonempty_Ico_subtype (h : a < b) : Nonempty (Ico a b) :=
#print axioms nonempty_Ico_subtype
  Nonempty.to_subtype (nonempty_Ico.mpr h)

theorem nonempty_Ioc_subtype (h : a < b) : Nonempty (Ioc a b) :=
#print axioms nonempty_Ioc_subtype
  Nonempty.to_subtype (nonempty_Ioc.mpr h)

theorem nonempty_Ioo_subtype [DenselyOrdered α] (h : a < b) : Nonempty (Ioo a b) :=
#print axioms nonempty_Ioo_subtype
  Nonempty.to_subtype (nonempty_Ioo.mpr h)

@[to_dual]
instance [NoMinOrder α] : NoMinOrder (Iio a) :=
  ⟨fun a =>
    let ⟨b, hb⟩ := exists_lt (a : α)
    ⟨⟨b, lt_trans hb a.2⟩, hb⟩⟩

@[to_dual]
instance [NoMinOrder α] : NoMinOrder (Iic a) :=
  ⟨fun a =>
    let ⟨b, hb⟩ := exists_lt (a : α)
    ⟨⟨b, hb.le.trans a.2⟩, hb⟩⟩

@[simp]
theorem Icc_eq_empty (h : ¬a ≤ b) : Icc a b = ∅ :=
#print axioms Icc_eq_empty
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans hb)

@[simp]
theorem Ico_eq_empty (h : ¬a < b) : Ico a b = ∅ :=
#print axioms Ico_eq_empty
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans_lt hb)

@[simp]
theorem Ioc_eq_empty (h : ¬a < b) : Ioc a b = ∅ :=
#print axioms Ioc_eq_empty
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans_le hb)

@[simp]
theorem Ioo_eq_empty (h : ¬a < b) : Ioo a b = ∅ :=
#print axioms Ioo_eq_empty
  eq_empty_iff_forall_notMem.2 fun _ ⟨ha, hb⟩ => h (ha.trans hb)

@[simp]
theorem Icc_eq_empty_of_lt (h : b < a) : Icc a b = ∅ :=
#print axioms Icc_eq_empty_of_lt
  Icc_eq_empty h.not_ge

@[simp]
theorem Ico_eq_empty_of_le (h : b ≤ a) : Ico a b = ∅ :=
#print axioms Ico_eq_empty_of_le
  Ico_eq_empty h.not_gt

@[simp]
theorem Ioc_eq_empty_of_le (h : b ≤ a) : Ioc a b = ∅ :=
#print axioms Ioc_eq_empty_of_le
  Ioc_eq_empty h.not_gt

@[simp]
theorem Ioo_eq_empty_of_le (h : b ≤ a) : Ioo a b = ∅ :=
#print axioms Ioo_eq_empty_of_le
  Ioo_eq_empty h.not_gt

theorem Ico_self (a : α) : Ico a a = ∅ :=
#print axioms Ico_self
  Ico_eq_empty <| lt_irrefl _

theorem Ioc_self (a : α) : Ioc a a = ∅ :=
#print axioms Ioc_self
  Ioc_eq_empty <| lt_irrefl _

theorem Ioo_self (a : α) : Ioo a a = ∅ :=
#print axioms Ioo_self
  Ioo_eq_empty <| lt_irrefl _

@[to_dual (attr := simp, gcongr)]
theorem Iic_subset_Iic : Iic a ⊆ Iic b ↔ a ≤ b :=
#print axioms Iic_subset_Iic
  ⟨fun h => h self_mem_Ici, fun h _ hx ↦ hx.trans h⟩

@[to_dual (attr := simp, gcongr)]
theorem Iic_ssubset_Iic : Iic a ⊂ Iic b ↔ a < b where
#print axioms Iic_ssubset_Iic
  mp h := by
    obtain ⟨ab, c, cb, ac⟩ := ssubset_iff_exists.mp h
    exact lt_of_le_not_ge (Iic_subset_Iic.mp ab) (fun h' ↦ ac (cb.trans h'))
  mpr h := (ssubset_iff_of_subset (Iic_subset_Iic.mpr h.le)).mpr
    ⟨b, self_mem_Iic, fun h' => h.not_ge h'⟩

@[to_dual (attr := simp)]
theorem Iic_subset_Iio : Iic a ⊆ Iio b ↔ a < b :=
#print axioms Iic_subset_Iio
  ⟨fun h => h self_mem_Iic, fun h _ hx => lt_of_le_of_lt hx h⟩

@[gcongr]
theorem Ioo_subset_Ioo (h₁ : a₂ ≤ a₁) (h₂ : b₁ ≤ b₂) : Ioo a₁ b₁ ⊆ Ioo a₂ b₂ := fun _ ⟨hx₁, hx₂⟩ =>
#print axioms Ioo_subset_Ioo
  ⟨h₁.trans_lt hx₁, hx₂.trans_le h₂⟩

theorem Ioo_subset_Ioo_left (h : a₁ ≤ a₂) : Ioo a₂ b ⊆ Ioo a₁ b :=
#print axioms Ioo_subset_Ioo_left
  Ioo_subset_Ioo h le_rfl

theorem Ioo_subset_Ioo_right (h : b₁ ≤ b₂) : Ioo a b₁ ⊆ Ioo a b₂ :=
#print axioms Ioo_subset_Ioo_right
  Ioo_subset_Ioo le_rfl h

@[gcongr]
theorem Ico_subset_Ico (h₁ : a₂ ≤ a₁) (h₂ : b₁ ≤ b₂) : Ico a₁ b₁ ⊆ Ico a₂ b₂ := fun _ ⟨hx₁, hx₂⟩ =>
#print axioms Ico_subset_Ico
  ⟨h₁.trans hx₁, hx₂.trans_le h₂⟩

theorem Ico_subset_Ico_left (h : a₁ ≤ a₂) : Ico a₂ b ⊆ Ico a₁ b :=
#print axioms Ico_subset_Ico_left
  Ico_subset_Ico h le_rfl

theorem Ico_subset_Ico_right (h : b₁ ≤ b₂) : Ico a b₁ ⊆ Ico a b₂ :=
#print axioms Ico_subset_Ico_right
  Ico_subset_Ico le_rfl h

@[gcongr]
theorem Icc_subset_Icc (h₁ : a₂ ≤ a₁) (h₂ : b₁ ≤ b₂) : Icc a₁ b₁ ⊆ Icc a₂ b₂ := fun _ ⟨hx₁, hx₂⟩ =>
#print axioms Icc_subset_Icc
  ⟨h₁.trans hx₁, le_trans hx₂ h₂⟩

theorem Icc_subset_Icc_left (h : a₁ ≤ a₂) : Icc a₂ b ⊆ Icc a₁ b :=
#print axioms Icc_subset_Icc_left
  Icc_subset_Icc h le_rfl

theorem Icc_subset_Icc_right (h : b₁ ≤ b₂) : Icc a b₁ ⊆ Icc a b₂ :=
#print axioms Icc_subset_Icc_right
  Icc_subset_Icc le_rfl h

theorem Icc_subset_Ioo (ha : a₂ < a₁) (hb : b₁ < b₂) : Icc a₁ b₁ ⊆ Ioo a₂ b₂ := fun _ hx =>
#print axioms Icc_subset_Ioo
  ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

theorem Icc_subset_Ici_self : Icc a b ⊆ Ici a := fun _ => And.left
#print axioms Icc_subset_Ici_self

theorem Icc_subset_Iic_self : Icc a b ⊆ Iic b := fun _ => And.right
#print axioms Icc_subset_Iic_self

theorem Ioc_subset_Iic_self : Ioc a b ⊆ Iic b := fun _ => And.right
#print axioms Ioc_subset_Iic_self

@[gcongr]
theorem Ioc_subset_Ioc (h₁ : a₂ ≤ a₁) (h₂ : b₁ ≤ b₂) : Ioc a₁ b₁ ⊆ Ioc a₂ b₂ := fun _ ⟨hx₁, hx₂⟩ =>
#print axioms Ioc_subset_Ioc
  ⟨h₁.trans_lt hx₁, hx₂.trans h₂⟩

theorem Ioc_subset_Ioc_left (h : a₁ ≤ a₂) : Ioc a₂ b ⊆ Ioc a₁ b :=
#print axioms Ioc_subset_Ioc_left
  Ioc_subset_Ioc h le_rfl

theorem Ioc_subset_Ioc_right (h : b₁ ≤ b₂) : Ioc a b₁ ⊆ Ioc a b₂ :=
#print axioms Ioc_subset_Ioc_right
  Ioc_subset_Ioc le_rfl h

theorem Ico_subset_Ioo_left (h₁ : a₁ < a₂) : Ico a₂ b ⊆ Ioo a₁ b := fun _ =>
#print axioms Ico_subset_Ioo_left
  And.imp_left h₁.trans_le

theorem Ioc_subset_Ioo_right (h : b₁ < b₂) : Ioc a b₁ ⊆ Ioo a b₂ := fun _ =>
#print axioms Ioc_subset_Ioo_right
  And.imp_right fun h' => h'.trans_lt h

theorem Icc_subset_Ico_right (h₁ : b₁ < b₂) : Icc a b₁ ⊆ Ico a b₂ := fun _ =>
#print axioms Icc_subset_Ico_right
  And.imp_right fun h₂ => h₂.trans_lt h₁

theorem Ioo_subset_Ico_self : Ioo a b ⊆ Ico a b := fun _ => And.imp_left le_of_lt
#print axioms Ioo_subset_Ico_self

theorem Ioo_subset_Ioc_self : Ioo a b ⊆ Ioc a b := fun _ => And.imp_right le_of_lt
#print axioms Ioo_subset_Ioc_self

theorem Ico_subset_Icc_self : Ico a b ⊆ Icc a b := fun _ => And.imp_right le_of_lt
#print axioms Ico_subset_Icc_self

theorem Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b := fun _ => And.imp_left le_of_lt
#print axioms Ioc_subset_Icc_self

theorem Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b :=
#print axioms Ioo_subset_Icc_self
  Subset.trans Ioo_subset_Ico_self Ico_subset_Icc_self

theorem Ico_subset_Iio_self : Ico a b ⊆ Iio b := fun _ => And.right
#print axioms Ico_subset_Iio_self

theorem Ioo_subset_Iio_self : Ioo a b ⊆ Iio b := fun _ => And.right
#print axioms Ioo_subset_Iio_self

theorem Ioc_subset_Ioi_self : Ioc a b ⊆ Ioi a := fun _ => And.left
#print axioms Ioc_subset_Ioi_self

theorem Ioo_subset_Ioi_self : Ioo a b ⊆ Ioi a := fun _ => And.left
#print axioms Ioo_subset_Ioi_self

@[to_dual]
theorem Iio_subset_Iic_self : Iio a ⊆ Iic a := fun _ hx => le_of_lt hx
#print axioms Iio_subset_Iic_self

theorem Ico_subset_Ici_self : Ico a b ⊆ Ici a := fun _ => And.left
#print axioms Ico_subset_Ici_self

@[to_dual]
theorem Iio_ssubset_Iic_self : Iio a ⊂ Iic a :=
#print axioms Iio_ssubset_Iic_self
  ⟨Iio_subset_Iic_self, fun h => lt_irrefl a (h le_rfl)⟩

theorem Icc_subset_Icc_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Icc a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ :=
#print axioms Icc_subset_Icc_iff
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ ⟨hx, hx'⟩ =>
    ⟨h.trans hx, hx'.trans h'⟩⟩

theorem Icc_subset_Ioo_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Ioo a₂ b₂ ↔ a₂ < a₁ ∧ b₁ < b₂ :=
#print axioms Icc_subset_Ioo_iff
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ ⟨hx, hx'⟩ =>
    ⟨h.trans_le hx, hx'.trans_lt h'⟩⟩

theorem Icc_subset_Ico_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Ico a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ < b₂ :=
#print axioms Icc_subset_Ico_iff
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ ⟨hx, hx'⟩ =>
    ⟨h.trans hx, hx'.trans_lt h'⟩⟩

theorem Icc_subset_Ioc_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Ioc a₂ b₂ ↔ a₂ < a₁ ∧ b₁ ≤ b₂ :=
#print axioms Icc_subset_Ioc_iff
  ⟨fun h => ⟨(h ⟨le_rfl, h₁⟩).1, (h ⟨h₁, le_rfl⟩).2⟩, fun ⟨h, h'⟩ _ ⟨hx, hx'⟩ =>
    ⟨h.trans_le hx, hx'.trans h'⟩⟩

theorem Icc_subset_Iio_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Iio b₂ ↔ b₁ < b₂ :=
#print axioms Icc_subset_Iio_iff
  ⟨fun h => h ⟨h₁, le_rfl⟩, fun h _ ⟨_, hx'⟩ => hx'.trans_lt h⟩

theorem Icc_subset_Ioi_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Ioi a₂ ↔ a₂ < a₁ :=
#print axioms Icc_subset_Ioi_iff
  ⟨fun h => h ⟨le_rfl, h₁⟩, fun h _ ⟨hx, _⟩ => h.trans_le hx⟩

theorem Icc_subset_Iic_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Iic b₂ ↔ b₁ ≤ b₂ :=
#print axioms Icc_subset_Iic_iff
  ⟨fun h => h ⟨h₁, le_rfl⟩, fun h _ ⟨_, hx'⟩ => hx'.trans h⟩

theorem Icc_subset_Ici_iff (h₁ : a₁ ≤ b₁) : Icc a₁ b₁ ⊆ Ici a₂ ↔ a₂ ≤ a₁ :=
#print axioms Icc_subset_Ici_iff
  ⟨fun h => h ⟨le_rfl, h₁⟩, fun h _ ⟨hx, _⟩ => h.trans hx⟩

theorem Icc_ssubset_Icc_left (hI : a₂ ≤ b₂) (ha : a₂ < a₁) (hb : b₁ ≤ b₂) : Icc a₁ b₁ ⊂ Icc a₂ b₂ :=
#print axioms Icc_ssubset_Icc_left
  (ssubset_iff_of_subset (Icc_subset_Icc (le_of_lt ha) hb)).mpr
    ⟨a₂, left_mem_Icc.mpr hI, not_and.mpr fun f _ => lt_irrefl a₂ (ha.trans_le f)⟩

theorem Icc_ssubset_Icc_right (hI : a₂ ≤ b₂) (ha : a₂ ≤ a₁) (hb : b₁ < b₂) :
#print axioms Icc_ssubset_Icc_right
    Icc a₁ b₁ ⊂ Icc a₂ b₂ :=
  (ssubset_iff_of_subset (Icc_subset_Icc ha (le_of_lt hb))).mpr
    ⟨b₂, right_mem_Icc.mpr hI, fun f => lt_irrefl b₁ (hb.trans_le f.2)⟩

/-- If `a ≤ b`, then `(-∞, a) ⊆ (-∞, b)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Iio_subset_Iio_iff`. -/
@[to_dual (attr := gcongr)
/-- If `a ≤ b`, then `(b, +∞) ⊆ (a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Ioi_subset_Ioi_iff`. -/]
theorem Iio_subset_Iio (h : a ≤ b) : Iio a ⊆ Iio b := fun _ hx => lt_of_lt_of_le hx h
#print axioms Iio_subset_Iio

/-- If `a < b`, then `(-∞, a) ⊂ (-∞, b)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Iio_ssubset_Iio_iff`. -/
@[to_dual (attr := gcongr)
/-- If `a < b`, then `(b, +∞) ⊂ (a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in linear orders, use `Ioi_ssubset_Ioi_iff`. -/]
theorem Iio_ssubset_Iio (h : a < b) : Iio a ⊂ Iio b :=
#print axioms Iio_ssubset_Iio
  (ssubset_iff_of_subset (Iio_subset_Iio h.le)).mpr ⟨a, h, lt_irrefl a⟩

/-- If `a ≤ b`, then `(-∞, a) ⊆ (-∞, b]`. In preorders, this is just an implication. If you need
the equivalence in dense linear orders, use `Iio_subset_Iic_iff`. -/
@[to_dual
/-- If `a ≤ b`, then `(b, +∞) ⊆ [a, +∞)`. In preorders, this is just an implication. If you need
the equivalence in dense linear orders, use `Ioi_subset_Ici_iff`. -/]
theorem Iio_subset_Iic (h : a ≤ b) : Iio a ⊆ Iic b :=
#print axioms Iio_subset_Iic
  Subset.trans (Iio_subset_Iio h) Iio_subset_Iic_self

theorem Ici_inter_Iic : Ici a ∩ Iic b = Icc a b :=
#print axioms Ici_inter_Iic
  rfl

theorem Ici_inter_Iio : Ici a ∩ Iio b = Ico a b :=
#print axioms Ici_inter_Iio
  rfl

theorem Ioi_inter_Iic : Ioi a ∩ Iic b = Ioc a b :=
#print axioms Ioi_inter_Iic
  rfl

theorem Ioi_inter_Iio : Ioi a ∩ Iio b = Ioo a b :=
#print axioms Ioi_inter_Iio
  rfl

theorem Iic_inter_Ici : Iic a ∩ Ici b = Icc b a :=
#print axioms Iic_inter_Ici
  inter_comm _ _

theorem Iio_inter_Ici : Iio a ∩ Ici b = Ico b a :=
#print axioms Iio_inter_Ici
  inter_comm _ _

theorem Iic_inter_Ioi : Iic a ∩ Ioi b = Ioc b a :=
#print axioms Iic_inter_Ioi
  inter_comm _ _

theorem Iio_inter_Ioi : Iio a ∩ Ioi b = Ioo b a :=
#print axioms Iio_inter_Ioi
  inter_comm _ _

theorem mem_Icc_of_Ioo (h : x ∈ Ioo a b) : x ∈ Icc a b :=
#print axioms mem_Icc_of_Ioo
  Ioo_subset_Icc_self h

theorem mem_Ico_of_Ioo (h : x ∈ Ioo a b) : x ∈ Ico a b :=
#print axioms mem_Ico_of_Ioo
  Ioo_subset_Ico_self h

theorem mem_Ioc_of_Ioo (h : x ∈ Ioo a b) : x ∈ Ioc a b :=
#print axioms mem_Ioc_of_Ioo
  Ioo_subset_Ioc_self h

theorem mem_Icc_of_Ico (h : x ∈ Ico a b) : x ∈ Icc a b :=
#print axioms mem_Icc_of_Ico
  Ico_subset_Icc_self h

theorem mem_Icc_of_Ioc (h : x ∈ Ioc a b) : x ∈ Icc a b :=
#print axioms mem_Icc_of_Ioc
  Ioc_subset_Icc_self h

theorem mem_Ici_of_Ioi (h : x ∈ Ioi a) : x ∈ Ici a :=
#print axioms mem_Ici_of_Ioi
  Ioi_subset_Ici_self h

theorem mem_Iic_of_Iio (h : x ∈ Iio a) : x ∈ Iic a :=
#print axioms mem_Iic_of_Iio
  Iio_subset_Iic_self h

theorem Icc_eq_empty_iff : Icc a b = ∅ ↔ ¬a ≤ b := by
#print axioms Icc_eq_empty_iff
  rw [← not_nonempty_iff_eq_empty, not_iff_not, nonempty_Icc]

theorem Ico_eq_empty_iff : Ico a b = ∅ ↔ ¬a < b := by
#print axioms Ico_eq_empty_iff
  rw [← not_nonempty_iff_eq_empty, not_iff_not, nonempty_Ico]

theorem Ioc_eq_empty_iff : Ioc a b = ∅ ↔ ¬a < b := by
#print axioms Ioc_eq_empty_iff
  rw [← not_nonempty_iff_eq_empty, not_iff_not, nonempty_Ioc]

theorem Ioo_eq_empty_iff [DenselyOrdered α] : Ioo a b = ∅ ↔ ¬a < b := by
#print axioms Ioo_eq_empty_iff
  rw [← not_nonempty_iff_eq_empty, not_iff_not, nonempty_Ioo]

@[to_dual]
theorem _root_.IsTop.Iic_eq (h : IsTop a) : Iic a = univ :=
#print axioms _root_.IsTop.Iic_eq
  eq_univ_of_forall h

@[to_dual (attr := simp)]
theorem Iio_eq_empty_iff : Iio a = ∅ ↔ IsMin a := by
#print axioms Iio_eq_empty_iff
  simp only [isMin_iff_forall_not_lt, eq_empty_iff_forall_notMem, mem_Iio]

@[to_dual (attr := simp)] alias ⟨_, _root_.IsMin.Iio_eq⟩ := Iio_eq_empty_iff

@[to_dual (attr := simp)]
lemma Iio_nonempty : (Iio a).Nonempty ↔ ¬ IsMin a := by simp [nonempty_iff_ne_empty]
#print axioms Iio_nonempty

theorem Iic_inter_Ioc_of_le (h : a ≤ c) : Iic a ∩ Ioc b c = Ioc b a :=
#print axioms Iic_inter_Ioc_of_le
  ext fun _ => ⟨fun H => ⟨H.2.1, H.1⟩, fun H => ⟨H.2, H.1, H.2.trans h⟩⟩

theorem notMem_Icc_of_lt (ha : c < a) : c ∉ Icc a b := fun h => ha.not_ge h.1
#print axioms notMem_Icc_of_lt

theorem notMem_Icc_of_gt (hb : b < c) : c ∉ Icc a b := fun h => hb.not_ge h.2
#print axioms notMem_Icc_of_gt

theorem notMem_Ico_of_lt (ha : c < a) : c ∉ Ico a b := fun h => ha.not_ge h.1
#print axioms notMem_Ico_of_lt

theorem notMem_Ioc_of_gt (hb : b < c) : c ∉ Ioc a b := fun h => hb.not_ge h.2
#print axioms notMem_Ioc_of_gt

@[deprecated (since := "2026-02-10")] alias notMem_Ioi_self := self_notMem_Ioi

@[deprecated (since := "2026-02-10")] alias notMem_Iio_self := self_notMem_Iio

theorem notMem_Ioc_of_le (ha : c ≤ a) : c ∉ Ioc a b := fun h => lt_irrefl _ <| h.1.trans_le ha
#print axioms notMem_Ioc_of_le

theorem notMem_Ico_of_ge (hb : b ≤ c) : c ∉ Ico a b := fun h => lt_irrefl _ <| h.2.trans_le hb
#print axioms notMem_Ico_of_ge

theorem notMem_Ioo_of_le (ha : c ≤ a) : c ∉ Ioo a b := fun h => lt_irrefl _ <| h.1.trans_le ha
#print axioms notMem_Ioo_of_le

theorem notMem_Ioo_of_ge (hb : b ≤ c) : c ∉ Ioo a b := fun h => lt_irrefl _ <| h.2.trans_le hb
#print axioms notMem_Ioo_of_ge

section matched_intervals

@[simp] theorem Icc_eq_Ioc_same_iff : Icc a b = Ioc a b ↔ ¬a ≤ b where
  mp h := by simpa using Set.ext_iff.mp h a
  mpr h := by rw [Icc_eq_empty h, Ioc_eq_empty (mt le_of_lt h)]

@[simp] theorem Icc_eq_Ico_same_iff : Icc a b = Ico a b ↔ ¬a ≤ b where
  mp h := by simpa using Set.ext_iff.mp h b
  mpr h := by rw [Icc_eq_empty h, Ico_eq_empty (mt le_of_lt h)]

@[simp] theorem Icc_eq_Ioo_same_iff : Icc a b = Ioo a b ↔ ¬a ≤ b where
  mp h := by simpa using Set.ext_iff.mp h b
  mpr h := by rw [Icc_eq_empty h, Ioo_eq_empty (mt le_of_lt h)]

@[simp] theorem Ioc_eq_Ico_same_iff : Ioc a b = Ico a b ↔ ¬a < b where
  mp h := by simpa using Set.ext_iff.mp h a
  mpr h := by rw [Ioc_eq_empty h, Ico_eq_empty h]

@[simp] theorem Ioo_eq_Ioc_same_iff : Ioo a b = Ioc a b ↔ ¬a < b where
  mp h := by simpa using Set.ext_iff.mp h b
  mpr h := by rw [Ioo_eq_empty h, Ioc_eq_empty h]

@[simp] theorem Ioo_eq_Ico_same_iff : Ioo a b = Ico a b ↔ ¬a < b where
  mp h := by simpa using Set.ext_iff.mp h a
  mpr h := by rw [Ioo_eq_empty h, Ico_eq_empty h]

-- Mirrored versions of the above for `simp`.

@[simp] theorem Ioc_eq_Icc_same_iff : Ioc a b = Icc a b ↔ ¬a ≤ b :=
  eq_comm.trans Icc_eq_Ioc_same_iff

@[simp] theorem Ico_eq_Icc_same_iff : Ico a b = Icc a b ↔ ¬a ≤ b :=
  eq_comm.trans Icc_eq_Ico_same_iff

@[simp] theorem Ioo_eq_Icc_same_iff : Ioo a b = Icc a b ↔ ¬a ≤ b :=
  eq_comm.trans Icc_eq_Ioo_same_iff

@[simp] theorem Ico_eq_Ioc_same_iff : Ico a b = Ioc a b ↔ ¬a < b :=
  eq_comm.trans Ioc_eq_Ico_same_iff

@[simp] theorem Ioc_eq_Ioo_same_iff : Ioc a b = Ioo a b ↔ ¬a < b :=
  eq_comm.trans Ioo_eq_Ioc_same_iff

@[simp] theorem Ico_eq_Ioo_same_iff : Ico a b = Ioo a b ↔ ¬a < b :=
  eq_comm.trans Ioo_eq_Ico_same_iff

end matched_intervals

end Preorder

section PartialOrder

variable [PartialOrder α] {a b c : α}

@[simp]
theorem Icc_self (a : α) : Icc a a = {a} :=
#print axioms Icc_self
  Set.ext <| by simp [Icc, le_antisymm_iff, and_comm]

instance instIccUnique : Unique (Set.Icc a a) where
  default := ⟨a, by simp⟩
  uniq y := Subtype.ext <| by simpa using y.2

@[simp]
theorem Icc_eq_singleton_iff : Icc a b = {c} ↔ a = c ∧ b = c := by
#print axioms Icc_eq_singleton_iff
  refine ⟨fun h => ?_, ?_⟩
  · have hab : a ≤ b := nonempty_Icc.1 (h.symm.subst <| singleton_nonempty c)
    exact
      ⟨eq_of_mem_singleton <| h ▸ left_mem_Icc.2 hab,
        eq_of_mem_singleton <| h ▸ right_mem_Icc.2 hab⟩
  · rintro ⟨rfl, rfl⟩
    exact Icc_self _

lemma subsingleton_Icc_of_ge (hba : b ≤ a) : Set.Subsingleton (Icc a b) :=
#print axioms subsingleton_Icc_of_ge
  fun _x ⟨hax, hxb⟩ _y ⟨hay, hyb⟩ ↦ le_antisymm
    (le_imp_le_of_le_of_le hxb hay hba) (le_imp_le_of_le_of_le hyb hax hba)

@[simp] lemma subsingleton_Icc_iff {α : Type*} [LinearOrder α] {a b : α} :
    Set.Subsingleton (Icc a b) ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, subsingleton_Icc_of_ge⟩
  contrapose! h
  exact ⟨a, ⟨le_refl _, h.le⟩, b, ⟨h.le, le_refl _⟩, h.ne⟩

@[simp]
theorem Icc_diff_left : Icc a b \ {a} = Ioc a b :=
#print axioms Icc_diff_left
  ext fun x => by simp [lt_iff_le_and_ne, eq_comm, and_right_comm]

@[simp]
theorem Icc_diff_right : Icc a b \ {b} = Ico a b :=
#print axioms Icc_diff_right
  ext fun x => by simp [lt_iff_le_and_ne, and_assoc]

@[simp]
theorem Ico_diff_left : Ico a b \ {a} = Ioo a b :=
#print axioms Ico_diff_left
  ext fun x => by simp [and_right_comm, ← lt_iff_le_and_ne, eq_comm]

@[simp]
theorem Ioc_diff_right : Ioc a b \ {b} = Ioo a b :=
#print axioms Ioc_diff_right
  ext fun x => by simp [and_assoc, ← lt_iff_le_and_ne]

@[simp]
theorem Icc_diff_both : Icc a b \ {a, b} = Ioo a b := by
#print axioms Icc_diff_both
  rw [insert_eq, ← diff_diff, Icc_diff_left, Ioc_diff_right]

@[to_dual (attr := simp) Ici_diff_left]
theorem Iic_diff_right : Iic a \ {a} = Iio a :=
#print axioms Iic_diff_right
  ext fun x => by simp [lt_iff_le_and_ne]

@[simp]
theorem Ico_diff_Ioo_same (h : a < b) : Ico a b \ Ioo a b = {a} := by
#print axioms Ico_diff_Ioo_same
  rw [← Ico_diff_left, diff_diff_cancel_left (singleton_subset_iff.2 <| left_mem_Ico.2 h)]

@[simp]
theorem Ioc_diff_Ioo_same (h : a < b) : Ioc a b \ Ioo a b = {b} := by
#print axioms Ioc_diff_Ioo_same
  rw [← Ioc_diff_right, diff_diff_cancel_left (singleton_subset_iff.2 <| right_mem_Ioc.2 h)]

@[simp]
theorem Icc_diff_Ico_same (h : a ≤ b) : Icc a b \ Ico a b = {b} := by
#print axioms Icc_diff_Ico_same
  rw [← Icc_diff_right, diff_diff_cancel_left (singleton_subset_iff.2 <| right_mem_Icc.2 h)]

@[simp]
theorem Icc_diff_Ioc_same (h : a ≤ b) : Icc a b \ Ioc a b = {a} := by
#print axioms Icc_diff_Ioc_same
  rw [← Icc_diff_left, diff_diff_cancel_left (singleton_subset_iff.2 <| left_mem_Icc.2 h)]

@[simp]
theorem Icc_diff_Ioo_same (h : a ≤ b) : Icc a b \ Ioo a b = {a, b} := by
#print axioms Icc_diff_Ioo_same
  rw [← Icc_diff_both, diff_diff_cancel_left]
  simp [insert_subset_iff, h]

@[to_dual (attr := simp)]
theorem Iic_diff_Iio_same : Iic a \ Iio a = {a} := by
#print axioms Iic_diff_Iio_same
  rw [← Iic_diff_right, diff_diff_cancel_left (singleton_subset_iff.2 self_mem_Iic)]

@[to_dual Ioi_union_left]
theorem Iio_union_right : Iio a ∪ {a} = Iic a :=
#print axioms Iio_union_right
  ext fun _ => le_iff_lt_or_eq.symm

theorem Ioo_union_left (hab : a < b) : Ioo a b ∪ {a} = Ico a b := by
#print axioms Ioo_union_left
  rw [← Ico_diff_left, diff_union_self,
    union_eq_self_of_subset_right (singleton_subset_iff.2 <| left_mem_Ico.2 hab)]

theorem Ioo_union_right (hab : a < b) : Ioo a b ∪ {b} = Ioc a b := by
#print axioms Ioo_union_right
  simpa only [Ioo_toDual, Ico_toDual] using Ioo_union_left hab.dual

theorem Ioo_union_both (h : a ≤ b) : Ioo a b ∪ {a, b} = Icc a b := by
#print axioms Ioo_union_both
  have : (Icc a b \ {a, b}) ∪ {a, b} = Icc a b := diff_union_of_subset fun
    | x, .inl rfl => left_mem_Icc.mpr h
    | x, .inr rfl => right_mem_Icc.mpr h
  rw [← this, Icc_diff_both]

theorem Ioc_union_left (hab : a ≤ b) : Ioc a b ∪ {a} = Icc a b := by
#print axioms Ioc_union_left
  rw [← Icc_diff_left, diff_union_self,
    union_eq_self_of_subset_right (singleton_subset_iff.2 <| left_mem_Icc.2 hab)]

theorem Ico_union_right (hab : a ≤ b) : Ico a b ∪ {b} = Icc a b := by
#print axioms Ico_union_right
  simpa only [Ioc_toDual, Icc_toDual] using Ioc_union_left hab.dual

@[simp]
theorem Ico_insert_right (h : a ≤ b) : insert b (Ico a b) = Icc a b := by
#print axioms Ico_insert_right
  rw [insert_eq, union_comm, Ico_union_right h]

@[simp]
theorem Ioc_insert_left (h : a ≤ b) : insert a (Ioc a b) = Icc a b := by
#print axioms Ioc_insert_left
  rw [insert_eq, union_comm, Ioc_union_left h]

@[simp]
theorem Ioo_insert_left (h : a < b) : insert a (Ioo a b) = Ico a b := by
#print axioms Ioo_insert_left
  rw [insert_eq, union_comm, Ioo_union_left h]

@[simp]
theorem Ioo_insert_right (h : a < b) : insert b (Ioo a b) = Ioc a b := by
#print axioms Ioo_insert_right
  rw [insert_eq, union_comm, Ioo_union_right h]

@[to_dual (attr := simp)]
theorem Iio_insert : insert a (Iio a) = Iic a :=
#print axioms Iio_insert
  ext fun _ => le_iff_eq_or_lt.symm

@[to_dual]
theorem mem_Iic_Iio_of_subset_of_subset {s : Set α} (ho : Iio a ⊆ s) (hc : s ⊆ Iic a) :
#print axioms mem_Iic_Iio_of_subset_of_subset
    s ∈ ({Iic a, Iio a} : Set (Set α)) :=
  by_cases
    (fun h : a ∈ s =>
      Or.inl <| Subset.antisymm hc <| by rw [← Iio_union_right, union_subset_iff]; simp [*])
    fun h =>
    Or.inr <| Subset.antisymm (fun _ hx => lt_of_le_of_ne (hc hx) fun heq => h <| heq.symm ▸ hx) ho

theorem mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset {s : Set α} (ho : Ioo a b ⊆ s) (hc : s ⊆ Icc a b) :
#print axioms mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    s ∈ ({Icc a b, Ico a b, Ioc a b, Ioo a b} : Set (Set α)) := by
  classical
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · refine Or.inl (Subset.antisymm hc ?_)
      rwa [← Ico_diff_left, diff_singleton_subset_iff, insert_eq_of_mem ha, ← Icc_diff_right,
        diff_singleton_subset_iff, insert_eq_of_mem hb] at ho
    · refine Or.inr <| Or.inl <| Subset.antisymm ?_ ?_
      · rw [← Icc_diff_right]
        exact subset_diff_singleton hc hb
      · rwa [← Ico_diff_left, diff_singleton_subset_iff, insert_eq_of_mem ha] at ho
    · refine Or.inr <| Or.inr <| Or.inl <| Subset.antisymm ?_ ?_
      · rw [← Icc_diff_left]
        exact subset_diff_singleton hc ha
      · rwa [← Ioc_diff_right, diff_singleton_subset_iff, insert_eq_of_mem hb] at ho
    · refine Or.inr <| Or.inr <| Or.inr <| Subset.antisymm ?_ ho
      rw [← Ico_diff_left, ← Icc_diff_right]
      apply_rules [subset_diff_singleton]

theorem eq_left_or_mem_Ioo_of_mem_Ico {x : α} (hmem : x ∈ Ico a b) : x = a ∨ x ∈ Ioo a b :=
#print axioms eq_left_or_mem_Ioo_of_mem_Ico
  hmem.1.eq_or_lt'.imp_right fun h => ⟨h, hmem.2⟩

theorem eq_right_or_mem_Ioo_of_mem_Ioc {x : α} (hmem : x ∈ Ioc a b) : x = b ∨ x ∈ Ioo a b :=
#print axioms eq_right_or_mem_Ioo_of_mem_Ioc
  hmem.2.eq_or_lt.imp_right <| And.intro hmem.1

theorem eq_endpoints_or_mem_Ioo_of_mem_Icc {x : α} (hmem : x ∈ Icc a b) :
#print axioms eq_endpoints_or_mem_Ioo_of_mem_Icc
    x = a ∨ x = b ∨ x ∈ Ioo a b :=
  hmem.1.eq_or_lt'.imp_right fun h => eq_right_or_mem_Ioo_of_mem_Ioc ⟨h, hmem.2⟩

@[to_dual]
theorem _root_.IsMin.Iic_eq (h : IsMin a) : Iic a = {a} :=
#print axioms _root_.IsMin.Iic_eq
  eq_singleton_iff_unique_mem.2 ⟨self_mem_Ici, fun _ => h.eq_of_le⟩

@[to_dual]
theorem Iic_injective : Injective (Iic : α → Set α) := fun _ _ =>
#print axioms Iic_injective
  eq_of_forall_le_iff ∘ Set.ext_iff.1

@[to_dual]
theorem Iic_inj : Iic a = Iic b ↔ a = b :=
#print axioms Iic_inj
  Iic_injective.eq_iff

@[simp]
theorem Icc_inter_Icc_eq_singleton (hab : a ≤ b) (hbc : b ≤ c) : Icc a b ∩ Icc b c = {b} := by
#print axioms Icc_inter_Icc_eq_singleton
  rw [← Ici_inter_Iic, ← Iic_inter_Ici, inter_inter_inter_comm, Iic_inter_Ici]
  simp [hab, hbc]

lemma Icc_eq_Icc_iff {d : α} (h : a ≤ b) :
#print axioms Icc_eq_Icc_iff
    Icc a b = Icc c d ↔ a = c ∧ b = d := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h' : c ≤ d := by
    by_contra contra; rw [Icc_eq_empty_iff.mpr contra, Icc_eq_empty_iff] at heq; contradiction
  simp only [Set.ext_iff, mem_Icc] at heq
  obtain ⟨-, h₁⟩ := (heq b).mp ⟨h, le_refl _⟩
  obtain ⟨h₂, -⟩ := (heq a).mp ⟨le_refl _, h⟩
  obtain ⟨h₃, -⟩ := (heq c).mpr ⟨le_refl _, h'⟩
  obtain ⟨-, h₄⟩ := (heq d).mpr ⟨h', le_refl _⟩
  exact ⟨le_antisymm h₃ h₂, le_antisymm h₁ h₄⟩

end PartialOrder

section OrderTop

@[to_dual (attr := simp)]
theorem Ici_top [PartialOrder α] [OrderTop α] : Ici (⊤ : α) = {⊤} :=
#print axioms Ici_top
  isMax_top.Ici_eq

@[to_dual]
theorem Iio_top [PartialOrder α] [OrderTop α] : Iio (⊤ : α) = {⊤}ᶜ :=
#print axioms Iio_top
  ext fun _ ↦ lt_top_iff_ne_top

variable [Preorder α] [OrderTop α] {a : α}

@[to_dual]
theorem Ioi_top : Ioi (⊤ : α) = ∅ :=
#print axioms Ioi_top
  isMax_top.Ioi_eq

@[to_dual (attr := simp)]
theorem Iic_top : Iic (⊤ : α) = univ :=
#print axioms Iic_top
  isTop_top.Iic_eq

@[simp]
theorem Icc_top : Icc a ⊤ = Ici a := by simp [← Ici_inter_Iic]
#print axioms Icc_top

@[simp]
theorem Ioc_top : Ioc a ⊤ = Ioi a := by simp [← Ioi_inter_Iic]
#print axioms Ioc_top

end OrderTop

section OrderBot

variable [Preorder α] [OrderBot α] {a : α}

@[simp]
theorem Icc_bot : Icc ⊥ a = Iic a := by simp [← Ici_inter_Iic]
#print axioms Icc_bot

@[simp]
theorem Ico_bot : Ico ⊥ a = Iio a := by simp [← Ici_inter_Iio]
#print axioms Ico_bot

end OrderBot

theorem Icc_bot_top [Preorder α] [BoundedOrder α] : Icc (⊥ : α) ⊤ = univ := by simp
#print axioms Icc_bot_top

section Lattice

section Inf

variable [SemilatticeInf α]

@[to_dual (attr := simp)]
theorem Iic_inter_Iic {a b : α} : Iic a ∩ Iic b = Iic (a ⊓ b) := by
#print axioms Iic_inter_Iic
  ext x
  simp [Iic]

@[simp]
theorem Ioc_inter_Iic (a b c : α) : Ioc a b ∩ Iic c = Ioc a (b ⊓ c) := by
#print axioms Ioc_inter_Iic
  rw [← Ioi_inter_Iic, ← Ioi_inter_Iic, inter_assoc, Iic_inter_Iic]

end Inf

section Sup

variable [SemilatticeSup α]

@[simp]
theorem Ico_inter_Ici (a b c : α) : Ico a b ∩ Ici c = Ico (a ⊔ c) b := by
#print axioms Ico_inter_Ici
  rw [← Ici_inter_Iio, ← Ici_inter_Iio, ← Ici_inter_Ici, inter_right_comm]

end Sup

section Both

variable [Lattice α] {a b c a₁ a₂ b₁ b₂ : α}

theorem Icc_inter_Icc : Icc a₁ b₁ ∩ Icc a₂ b₂ = Icc (a₁ ⊔ a₂) (b₁ ⊓ b₂) := by
#print axioms Icc_inter_Icc
  simp only [Ici_inter_Iic.symm, Ici_inter_Ici.symm, Iic_inter_Iic.symm]; ac_rfl

end Both

end Lattice

/-! ### Closed intervals in `α × β` -/

section Prod

variable {β : Type*} [Preorder α] [Preorder β]

@[to_dual (attr := simp)]
theorem Iic_prod_Iic (a : α) (b : β) : Iic a ×ˢ Iic b = Iic (a, b) :=
#print axioms Iic_prod_Iic
  rfl

@[to_dual]
theorem Iic_prod_eq (a : α × β) : Iic a = Iic a.1 ×ˢ Iic a.2 :=
#print axioms Iic_prod_eq
  rfl

@[simp]
theorem Icc_prod_Icc (a₁ a₂ : α) (b₁ b₂ : β) : Icc a₁ a₂ ×ˢ Icc b₁ b₂ = Icc (a₁, b₁) (a₂, b₂) := by
#print axioms Icc_prod_Icc
  ext ⟨x, y⟩
  simp [and_assoc, and_left_comm]

theorem Icc_prod_eq (a b : α × β) : Icc a b = Icc a.1 b.1 ×ˢ Icc a.2 b.2 := by simp
#print axioms Icc_prod_eq

end Prod

end Set

/-! ### Lemmas about intervals in dense orders -/

section Dense

variable (α) [Preorder α] [DenselyOrdered α] {x y : α}

instance : NoMinOrder (Set.Ioo x y) :=
  ⟨fun ⟨a, ha₁, ha₂⟩ => by
    rcases exists_between ha₁ with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, hb₁, hb₂.trans ha₂⟩, hb₂⟩⟩

instance : NoMinOrder (Set.Ioc x y) :=
  ⟨fun ⟨a, ha₁, ha₂⟩ => by
    rcases exists_between ha₁ with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, hb₁, hb₂.le.trans ha₂⟩, hb₂⟩⟩

instance : NoMinOrder (Set.Ioi x) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases exists_between ha with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, hb₁⟩, hb₂⟩⟩

instance : NoMaxOrder (Set.Ioo x y) :=
  ⟨fun ⟨a, ha₁, ha₂⟩ => by
    rcases exists_between ha₂ with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, ha₁.trans hb₁, hb₂⟩, hb₁⟩⟩

instance : NoMaxOrder (Set.Ico x y) :=
  ⟨fun ⟨a, ha₁, ha₂⟩ => by
    rcases exists_between ha₂ with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, ha₁.trans hb₁.le, hb₂⟩, hb₁⟩⟩

instance : NoMaxOrder (Set.Iio x) :=
  ⟨fun ⟨a, ha⟩ => by
    rcases exists_between ha with ⟨b, hb₁, hb₂⟩
    exact ⟨⟨b, hb₂⟩, hb₁⟩⟩

end Dense

/-! ### Intervals in `Prop` -/

namespace Set

@[simp] lemma Iic_False : Iic False = {False} := by aesop
@[simp] lemma Iic_True : Iic True = univ := by aesop
@[simp] lemma Ici_False : Ici False = univ := by aesop
@[simp] lemma Ici_True : Ici True = {True} := by aesop
lemma Iio_False : Iio False = ∅ := by aesop
#print axioms Iio_False
@[simp] lemma Iio_True : Iio True = {False} := by aesop (add simp [Ioi, lt_iff_le_not_ge])
@[simp] lemma Ioi_False : Ioi False = {True} := by aesop (add simp [Ioi, lt_iff_le_not_ge])
lemma Ioi_True : Ioi True = ∅ := by aesop
#print axioms Ioi_True

end Set

#print axioms Ico_subset_Ici
#print axioms decidableMemIio
#print axioms decidableMemIic
#print axioms decidableMemIoo
#print axioms decidableMemIco
#print axioms decidableMemIcc
#print axioms decidableMemIoc
#print axioms left_notMem_Ioo
#print axioms left_notMem_Ioc
#print axioms left_mem_Ioo
#print axioms left_mem_Ioc
#print axioms left_mem_Ico
#print axioms left_mem_Icc
#print axioms right_notMem_Ioo
#print axioms right_notMem_Ico
#print axioms right_mem_Ioo
#print axioms right_mem_Ico
#print axioms right_mem_Ioc
#print axioms right_mem_Icc
#print axioms Iio_toDual
#print axioms Iic_toDual
#print axioms Icc_toDual
#print axioms Ioc_toDual
#print axioms Ico_toDual
#print axioms Ioo_toDual
#print axioms Iio_ofDual
#print axioms Iic_ofDual
#print axioms Icc_ofDual
#print axioms Ico_ofDual
#print axioms Ioc_ofDual
#print axioms Ioo_ofDual
#print axioms nonempty_Iio
#print axioms nonempty_Iic
#print axioms nonempty_Icc
#print axioms nonempty_Ico
#print axioms nonempty_Ioc
#print axioms nonempty_Ioo
#print axioms nonempty_Iio_subtype
#print axioms nonempty_Iic_subtype
#print axioms nonempty_Icc_subtype
#print axioms nonempty_Ico_subtype
#print axioms nonempty_Ioc_subtype
#print axioms nonempty_Ioo_subtype
#print axioms Icc_eq_empty
#print axioms Ico_eq_empty
#print axioms Ioc_eq_empty
#print axioms Ioo_eq_empty
#print axioms Icc_eq_empty_of_lt
#print axioms Ico_eq_empty_of_le
#print axioms Ioc_eq_empty_of_le
#print axioms Ioo_eq_empty_of_le
#print axioms Ico_self
#print axioms Ioc_self
#print axioms Ioo_self
#print axioms Iic_subset_Iic
#print axioms Iic_ssubset_Iic
#print axioms Iic_subset_Iio
#print axioms Ioo_subset_Ioo
#print axioms Ioo_subset_Ioo_left
#print axioms Ioo_subset_Ioo_right
#print axioms Ico_subset_Ico
#print axioms Ico_subset_Ico_left
#print axioms Ico_subset_Ico_right
#print axioms Icc_subset_Icc
#print axioms Icc_subset_Icc_left
#print axioms Icc_subset_Icc_right
#print axioms Icc_subset_Ioo
#print axioms Icc_subset_Ici_self
#print axioms Icc_subset_Iic_self
#print axioms Ioc_subset_Iic_self
#print axioms Ioc_subset_Ioc
#print axioms Ioc_subset_Ioc_left
#print axioms Ioc_subset_Ioc_right
#print axioms Ico_subset_Ioo_left
#print axioms Ioc_subset_Ioo_right
#print axioms Icc_subset_Ico_right
#print axioms Ioo_subset_Ico_self
#print axioms Ioo_subset_Ioc_self
#print axioms Ico_subset_Icc_self
#print axioms Ioc_subset_Icc_self
#print axioms Ioo_subset_Icc_self
#print axioms Ico_subset_Iio_self
#print axioms Ioo_subset_Iio_self
#print axioms Ioc_subset_Ioi_self
#print axioms Ioo_subset_Ioi_self
#print axioms Iio_subset_Iic_self
#print axioms Ico_subset_Ici_self
#print axioms Iio_ssubset_Iic_self
#print axioms Icc_subset_Icc_iff
#print axioms Icc_subset_Ioo_iff
#print axioms Icc_subset_Ico_iff
#print axioms Icc_subset_Ioc_iff
#print axioms Icc_subset_Iio_iff
#print axioms Icc_subset_Ioi_iff
#print axioms Icc_subset_Iic_iff
#print axioms Icc_subset_Ici_iff
#print axioms Icc_ssubset_Icc_left
#print axioms Icc_ssubset_Icc_right
#print axioms Iio_subset_Iio
#print axioms Iio_ssubset_Iio
#print axioms Iio_subset_Iic
#print axioms Ici_inter_Iic
#print axioms Ici_inter_Iio
#print axioms Ioi_inter_Iic
#print axioms Ioi_inter_Iio
#print axioms Iic_inter_Ici
#print axioms Iio_inter_Ici
#print axioms Iic_inter_Ioi
#print axioms Iio_inter_Ioi
#print axioms mem_Icc_of_Ioo
#print axioms mem_Ico_of_Ioo
#print axioms mem_Ioc_of_Ioo
#print axioms mem_Icc_of_Ico
#print axioms mem_Icc_of_Ioc
#print axioms mem_Ici_of_Ioi
#print axioms mem_Iic_of_Iio
#print axioms Icc_eq_empty_iff
#print axioms Ico_eq_empty_iff
#print axioms Ioc_eq_empty_iff
#print axioms Ioo_eq_empty_iff
#print axioms _root_.IsTop.Iic_eq
#print axioms Iio_eq_empty_iff
#print axioms Iio_nonempty
#print axioms Iic_inter_Ioc_of_le
#print axioms notMem_Icc_of_lt
#print axioms notMem_Icc_of_gt
#print axioms notMem_Ico_of_lt
#print axioms notMem_Ioc_of_gt
#print axioms notMem_Ioc_of_le
#print axioms notMem_Ico_of_ge
#print axioms notMem_Ioo_of_le
#print axioms notMem_Ioo_of_ge
#print axioms Icc_self
#print axioms instIccUnique
#print axioms Icc_eq_singleton_iff
#print axioms subsingleton_Icc_of_ge
#print axioms Icc_diff_left
#print axioms Icc_diff_right
#print axioms Ico_diff_left
#print axioms Ioc_diff_right
#print axioms Icc_diff_both
#print axioms Iic_diff_right
#print axioms Ico_diff_Ioo_same
#print axioms Ioc_diff_Ioo_same
#print axioms Icc_diff_Ico_same
#print axioms Icc_diff_Ioc_same
#print axioms Icc_diff_Ioo_same
#print axioms Iic_diff_Iio_same
#print axioms Iio_union_right
#print axioms Ioo_union_left
#print axioms Ioo_union_right
#print axioms Ioo_union_both
#print axioms Ioc_union_left
#print axioms Ico_union_right
#print axioms Ico_insert_right
#print axioms Ioc_insert_left
#print axioms Ioo_insert_left
#print axioms Ioo_insert_right
#print axioms Iio_insert
#print axioms mem_Iic_Iio_of_subset_of_subset
#print axioms mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
#print axioms eq_left_or_mem_Ioo_of_mem_Ico
#print axioms eq_right_or_mem_Ioo_of_mem_Ioc
#print axioms eq_endpoints_or_mem_Ioo_of_mem_Icc
#print axioms _root_.IsMin.Iic_eq
#print axioms Iic_injective
#print axioms Iic_inj
#print axioms Icc_inter_Icc_eq_singleton
#print axioms Icc_eq_Icc_iff
#print axioms Ici_top
#print axioms Iio_top
#print axioms Ioi_top
#print axioms Iic_top
#print axioms Icc_top
#print axioms Ioc_top
#print axioms Icc_bot
#print axioms Ico_bot
#print axioms Icc_bot_top
#print axioms Iic_inter_Iic
#print axioms Ioc_inter_Iic
#print axioms Ico_inter_Ici
#print axioms Icc_inter_Icc
#print axioms Iic_prod_Iic
#print axioms Iic_prod_eq
#print axioms Icc_prod_Icc
#print axioms Icc_prod_eq
#print axioms Iio_False
#print axioms Ioi_True

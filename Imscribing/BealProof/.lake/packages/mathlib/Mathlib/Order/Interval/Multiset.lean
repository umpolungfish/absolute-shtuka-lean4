/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.Interval.Finset.Basic

/-!
# Intervals as multisets

This file defines intervals as multisets.

## Main declarations

In a `LocallyFiniteOrder`,
* `Multiset.Icc`: Closed-closed interval as a multiset.
* `Multiset.Ico`: Closed-open interval as a multiset.
* `Multiset.Ioc`: Open-closed interval as a multiset.
* `Multiset.Ioo`: Open-open interval as a multiset.

In a `LocallyFiniteOrderTop`,
* `Multiset.Ici`: Closed-infinite interval as a multiset.
* `Multiset.Ioi`: Open-infinite interval as a multiset.

In a `LocallyFiniteOrderBot`,
* `Multiset.Iic`: Infinite-open interval as a multiset.
* `Multiset.Iio`: Infinite-closed interval as a multiset.

## TODO

Do we really need this file at all? (March 2024)
-/

@[expose] public section


variable {α : Type*}

namespace Multiset

section LocallyFiniteOrder
variable [Preorder α] [LocallyFiniteOrder α] {a b x : α}

/-- The multiset of elements `x` such that `a ≤ x` and `x ≤ b`. Basically `Set.Icc a b` as a
multiset. -/
def Icc (a b : α) : Multiset α := (Finset.Icc a b).val

/-- The multiset of elements `x` such that `a ≤ x` and `x < b`. Basically `Set.Ico a b` as a
multiset. -/
def Ico (a b : α) : Multiset α := (Finset.Ico a b).val

/-- The multiset of elements `x` such that `a < x` and `x ≤ b`. Basically `Set.Ioc a b` as a
multiset. -/
def Ioc (a b : α) : Multiset α := (Finset.Ioc a b).val

/-- The multiset of elements `x` such that `a < x` and `x < b`. Basically `Set.Ioo a b` as a
multiset. -/
def Ioo (a b : α) : Multiset α := (Finset.Ioo a b).val

@[simp] lemma mem_Icc : x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b := by rw [Icc, ← Finset.mem_def, Finset.mem_Icc]

@[simp] lemma mem_Ico : x ∈ Ico a b ↔ a ≤ x ∧ x < b := by rw [Ico, ← Finset.mem_def, Finset.mem_Ico]

@[simp] lemma mem_Ioc : x ∈ Ioc a b ↔ a < x ∧ x ≤ b := by rw [Ioc, ← Finset.mem_def, Finset.mem_Ioc]

@[simp] lemma mem_Ioo : x ∈ Ioo a b ↔ a < x ∧ x < b := by rw [Ioo, ← Finset.mem_def, Finset.mem_Ioo]

end LocallyFiniteOrder

section LocallyFiniteOrderTop

variable [Preorder α] [LocallyFiniteOrderTop α] {a x : α}

/-- The multiset of elements `x` such that `a ≤ x`. Basically `Set.Ici a` as a multiset. -/
def Ici (a : α) : Multiset α := (Finset.Ici a).val

/-- The multiset of elements `x` such that `a < x`. Basically `Set.Ioi a` as a multiset. -/
def Ioi (a : α) : Multiset α := (Finset.Ioi a).val

@[simp] lemma mem_Ici : x ∈ Ici a ↔ a ≤ x := by rw [Ici, ← Finset.mem_def, Finset.mem_Ici]

@[simp] lemma mem_Ioi : x ∈ Ioi a ↔ a < x := by rw [Ioi, ← Finset.mem_def, Finset.mem_Ioi]

end LocallyFiniteOrderTop

section LocallyFiniteOrderBot
variable [Preorder α] [LocallyFiniteOrderBot α] {b x : α}

/-- The multiset of elements `x` such that `x ≤ b`. Basically `Set.Iic b` as a multiset. -/
def Iic (b : α) : Multiset α := (Finset.Iic b).val

/-- The multiset of elements `x` such that `x < b`. Basically `Set.Iio b` as a multiset. -/
def Iio (b : α) : Multiset α := (Finset.Iio b).val

@[simp] lemma mem_Iic : x ∈ Iic b ↔ x ≤ b := by rw [Iic, ← Finset.mem_def, Finset.mem_Iic]

@[simp] lemma mem_Iio : x ∈ Iio b ↔ x < b := by rw [Iio, ← Finset.mem_def, Finset.mem_Iio]

end LocallyFiniteOrderBot

section Preorder

variable [Preorder α] [LocallyFiniteOrder α] {a b c : α}

theorem nodup_Icc : (Icc a b).Nodup :=
#print axioms nodup_Icc
  Finset.nodup _

theorem nodup_Ico : (Ico a b).Nodup :=
#print axioms nodup_Ico
  Finset.nodup _

theorem nodup_Ioc : (Ioc a b).Nodup :=
#print axioms nodup_Ioc
  Finset.nodup _

theorem nodup_Ioo : (Ioo a b).Nodup :=
#print axioms nodup_Ioo
  Finset.nodup _

@[simp]
theorem Icc_eq_zero_iff : Icc a b = 0 ↔ ¬a ≤ b := by
#print axioms Icc_eq_zero_iff
  rw [Icc, Finset.val_eq_zero, Finset.Icc_eq_empty_iff]

@[simp]
theorem Ico_eq_zero_iff : Ico a b = 0 ↔ ¬a < b := by
#print axioms Ico_eq_zero_iff
  rw [Ico, Finset.val_eq_zero, Finset.Ico_eq_empty_iff]

@[simp]
theorem Ioc_eq_zero_iff : Ioc a b = 0 ↔ ¬a < b := by
#print axioms Ioc_eq_zero_iff
  rw [Ioc, Finset.val_eq_zero, Finset.Ioc_eq_empty_iff]

@[simp]
theorem Ioo_eq_zero_iff [DenselyOrdered α] : Ioo a b = 0 ↔ ¬a < b := by
#print axioms Ioo_eq_zero_iff
  rw [Ioo, Finset.val_eq_zero, Finset.Ioo_eq_empty_iff]

alias ⟨_, Icc_eq_zero⟩ := Icc_eq_zero_iff

alias ⟨_, Ico_eq_zero⟩ := Ico_eq_zero_iff

alias ⟨_, Ioc_eq_zero⟩ := Ioc_eq_zero_iff

@[simp]
theorem Ioo_eq_zero (h : ¬a < b) : Ioo a b = 0 :=
#print axioms Ioo_eq_zero
  eq_zero_iff_forall_notMem.2 fun _x hx => h ((mem_Ioo.1 hx).1.trans (mem_Ioo.1 hx).2)

@[simp]
theorem Icc_eq_zero_of_lt (h : b < a) : Icc a b = 0 :=
#print axioms Icc_eq_zero_of_lt
  Icc_eq_zero h.not_ge

@[simp]
theorem Ico_eq_zero_of_le (h : b ≤ a) : Ico a b = 0 :=
#print axioms Ico_eq_zero_of_le
  Ico_eq_zero h.not_gt

@[simp]
theorem Ioc_eq_zero_of_le (h : b ≤ a) : Ioc a b = 0 :=
#print axioms Ioc_eq_zero_of_le
  Ioc_eq_zero h.not_gt

@[simp]
theorem Ioo_eq_zero_of_le (h : b ≤ a) : Ioo a b = 0 :=
#print axioms Ioo_eq_zero_of_le
  Ioo_eq_zero h.not_gt

variable (a)

theorem Ico_self : Ico a a = 0 := by rw [Ico, Finset.Ico_self, Finset.empty_val]
#print axioms Ico_self

theorem Ioc_self : Ioc a a = 0 := by rw [Ioc, Finset.Ioc_self, Finset.empty_val]
#print axioms Ioc_self

theorem Ioo_self : Ioo a a = 0 := by rw [Ioo, Finset.Ioo_self, Finset.empty_val]
#print axioms Ioo_self

variable {a}

theorem left_mem_Icc : a ∈ Icc a b ↔ a ≤ b :=
#print axioms left_mem_Icc
  Finset.left_mem_Icc

theorem left_mem_Ico : a ∈ Ico a b ↔ a < b :=
#print axioms left_mem_Ico
  Finset.left_mem_Ico

theorem right_mem_Icc : b ∈ Icc a b ↔ a ≤ b :=
#print axioms right_mem_Icc
  Finset.right_mem_Icc

theorem right_mem_Ioc : b ∈ Ioc a b ↔ a < b :=
#print axioms right_mem_Ioc
  Finset.right_mem_Ioc

theorem left_notMem_Ioc : a ∉ Ioc a b :=
#print axioms left_notMem_Ioc
  Finset.left_notMem_Ioc

theorem left_notMem_Ioo : a ∉ Ioo a b :=
#print axioms left_notMem_Ioo
  Finset.left_notMem_Ioo

theorem right_notMem_Ico : b ∉ Ico a b :=
#print axioms right_notMem_Ico
  Finset.right_notMem_Ico

theorem right_notMem_Ioo : b ∉ Ioo a b :=
#print axioms right_notMem_Ioo
  Finset.right_notMem_Ioo

theorem Ico_filter_lt_of_le_left [DecidablePred (· < c)] (hca : c ≤ a) :
#print axioms Ico_filter_lt_of_le_left
    ((Ico a b).filter fun x => x < c) = ∅ := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_lt_of_le_left hca]
  rfl

theorem Ico_filter_lt_of_right_le [DecidablePred (· < c)] (hbc : b ≤ c) :
#print axioms Ico_filter_lt_of_right_le
    ((Ico a b).filter fun x => x < c) = Ico a b := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_lt_of_right_le hbc]

theorem Ico_filter_lt_of_le_right [DecidablePred (· < c)] (hcb : c ≤ b) :
#print axioms Ico_filter_lt_of_le_right
    ((Ico a b).filter fun x => x < c) = Ico a c := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_lt_of_le_right hcb]
  rfl

theorem Ico_filter_le_of_le_left [DecidablePred (c ≤ ·)] (hca : c ≤ a) :
#print axioms Ico_filter_le_of_le_left
    ((Ico a b).filter fun x => c ≤ x) = Ico a b := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_le_of_le_left hca]

theorem Ico_filter_le_of_right_le [DecidablePred (b ≤ ·)] :
#print axioms Ico_filter_le_of_right_le
    ((Ico a b).filter fun x => b ≤ x) = ∅ := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_le_of_right_le]
  rfl

theorem Ico_filter_le_of_left_le [DecidablePred (c ≤ ·)] (hac : a ≤ c) :
#print axioms Ico_filter_le_of_left_le
    ((Ico a b).filter fun x => c ≤ x) = Ico c b := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_le_of_left_le hac]
  rfl

end Preorder

section PartialOrder

variable [PartialOrder α] [LocallyFiniteOrder α] {a b : α}

@[simp]
theorem Icc_self (a : α) : Icc a a = {a} := by rw [Icc, Finset.Icc_self, Finset.singleton_val]
#print axioms Icc_self

theorem Ico_cons_right (h : a ≤ b) : b ::ₘ Ico a b = Icc a b := by
#print axioms Ico_cons_right
  classical
    rw [Ico, ← Finset.insert_val_of_notMem right_notMem_Ico, Finset.Ico_insert_right h]
    rfl

theorem Ioo_cons_left (h : a < b) : a ::ₘ Ioo a b = Ico a b := by
#print axioms Ioo_cons_left
  classical
    rw [Ioo, ← Finset.insert_val_of_notMem left_notMem_Ioo, Finset.Ioo_insert_left h]
    rfl

theorem Ico_disjoint_Ico {a b c d : α} (h : b ≤ c) : Disjoint (Ico a b) (Ico c d) :=
#print axioms Ico_disjoint_Ico
  disjoint_left.mpr fun hab hbc => by
    rw [mem_Ico] at hab hbc
    exact hab.2.not_ge (h.trans hbc.1)

@[simp]
theorem Ico_inter_Ico_of_le [DecidableEq α] {a b c d : α} (h : b ≤ c) : Ico a b ∩ Ico c d = 0 :=
#print axioms Ico_inter_Ico_of_le
  Multiset.inter_eq_zero_iff_disjoint.2 <| Ico_disjoint_Ico h

theorem Ico_filter_le_left {a b : α} [DecidablePred (· ≤ a)] (hab : a < b) :
#print axioms Ico_filter_le_left
    ((Ico a b).filter fun x => x ≤ a) = {a} := by
  rw [Ico, ← Finset.filter_val, Finset.Ico_filter_le_left hab]
  rfl

theorem card_Ico_eq_card_Icc_sub_one (a b : α) : card (Ico a b) = card (Icc a b) - 1 :=
#print axioms card_Ico_eq_card_Icc_sub_one
  Finset.card_Ico_eq_card_Icc_sub_one _ _

theorem card_Ioc_eq_card_Icc_sub_one (a b : α) : card (Ioc a b) = card (Icc a b) - 1 :=
#print axioms card_Ioc_eq_card_Icc_sub_one
  Finset.card_Ioc_eq_card_Icc_sub_one _ _

theorem card_Ioo_eq_card_Ico_sub_one (a b : α) : card (Ioo a b) = card (Ico a b) - 1 :=
#print axioms card_Ioo_eq_card_Ico_sub_one
  Finset.card_Ioo_eq_card_Ico_sub_one _ _

theorem card_Ioo_eq_card_Icc_sub_two (a b : α) : card (Ioo a b) = card (Icc a b) - 2 :=
#print axioms card_Ioo_eq_card_Icc_sub_two
  Finset.card_Ioo_eq_card_Icc_sub_two _ _

end PartialOrder

section LinearOrder

variable [LinearOrder α] [LocallyFiniteOrder α] {a b c d : α}

theorem Ico_subset_Ico_iff {a₁ b₁ a₂ b₂ : α} (h : a₁ < b₁) :
#print axioms Ico_subset_Ico_iff
    Ico a₁ b₁ ⊆ Ico a₂ b₂ ↔ a₂ ≤ a₁ ∧ b₁ ≤ b₂ :=
  Finset.Ico_subset_Ico_iff h

theorem Ico_add_Ico_eq_Ico {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
#print axioms Ico_add_Ico_eq_Ico
    Ico a b + Ico b c = Ico a c := by
  rw [add_eq_union_iff_disjoint.2 (Ico_disjoint_Ico le_rfl), Ico, Ico, Ico, ← Finset.union_val,
    Finset.Ico_union_Ico_eq_Ico hab hbc]

theorem Ico_inter_Ico : Ico a b ∩ Ico c d = Ico (max a c) (min b d) := by
#print axioms Ico_inter_Ico
  rw [Ico, Ico, Ico, ← Finset.inter_val, Finset.Ico_inter_Ico]

@[simp]
theorem Ico_filter_lt (a b c : α) : ((Ico a b).filter fun x => x < c) = Ico a (min b c) := by
#print axioms Ico_filter_lt
  rw [Ico, Ico, ← Finset.filter_val, Finset.Ico_filter_lt]

@[simp]
theorem Ico_filter_le (a b c : α) : ((Ico a b).filter fun x => c ≤ x) = Ico (max a c) b := by
#print axioms Ico_filter_le
  rw [Ico, Ico, ← Finset.filter_val, Finset.Ico_filter_le]

@[simp]
theorem Ico_sub_Ico_left (a b c : α) : Ico a b - Ico a c = Ico (max a c) b := by
#print axioms Ico_sub_Ico_left
  rw [Ico, Ico, Ico, ← Finset.sdiff_val, Finset.Ico_diff_Ico_left]

@[simp]
theorem Ico_sub_Ico_right (a b c : α) : Ico a b - Ico c b = Ico a (min b c) := by
#print axioms Ico_sub_Ico_right
  rw [Ico, Ico, Ico, ← Finset.sdiff_val, Finset.Ico_diff_Ico_right]

end LinearOrder
end Multiset

#print axioms Icc
#print axioms Ico
#print axioms Ioc
#print axioms Ioo
#print axioms Ici
#print axioms Ioi
#print axioms Iic
#print axioms Iio
#print axioms nodup_Icc
#print axioms nodup_Ico
#print axioms nodup_Ioc
#print axioms nodup_Ioo
#print axioms Icc_eq_zero_iff
#print axioms Ico_eq_zero_iff
#print axioms Ioc_eq_zero_iff
#print axioms Ioo_eq_zero_iff
#print axioms Ioo_eq_zero
#print axioms Icc_eq_zero_of_lt
#print axioms Ico_eq_zero_of_le
#print axioms Ioc_eq_zero_of_le
#print axioms Ioo_eq_zero_of_le
#print axioms Ico_self
#print axioms Ioc_self
#print axioms Ioo_self
#print axioms left_mem_Icc
#print axioms left_mem_Ico
#print axioms right_mem_Icc
#print axioms right_mem_Ioc
#print axioms left_notMem_Ioc
#print axioms left_notMem_Ioo
#print axioms right_notMem_Ico
#print axioms right_notMem_Ioo
#print axioms Ico_filter_lt_of_le_left
#print axioms Ico_filter_lt_of_right_le
#print axioms Ico_filter_lt_of_le_right
#print axioms Ico_filter_le_of_le_left
#print axioms Ico_filter_le_of_right_le
#print axioms Ico_filter_le_of_left_le
#print axioms Icc_self
#print axioms Ico_cons_right
#print axioms Ioo_cons_left
#print axioms Ico_disjoint_Ico
#print axioms Ico_inter_Ico_of_le
#print axioms Ico_filter_le_left
#print axioms card_Ico_eq_card_Icc_sub_one
#print axioms card_Ioc_eq_card_Icc_sub_one
#print axioms card_Ioo_eq_card_Ico_sub_one
#print axioms card_Ioo_eq_card_Icc_sub_two
#print axioms Ico_subset_Ico_iff
#print axioms Ico_add_Ico_eq_Ico
#print axioms Ico_inter_Ico
#print axioms Ico_filter_lt
#print axioms Ico_filter_le
#print axioms Ico_sub_Ico_left
#print axioms Ico_sub_Ico_right

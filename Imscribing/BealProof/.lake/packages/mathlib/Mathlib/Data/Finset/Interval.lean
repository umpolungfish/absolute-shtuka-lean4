/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Yury Kudryashov
-/
module

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Intervals of finsets as finsets

This file provides the `LocallyFiniteOrder` instance for `Finset α` and calculates the cardinality
of finite intervals of finsets.

If `s t : Finset α`, then `Finset.Icc s t` is the finset of finsets which include `s` and are
included in `t`. For example,
`Finset.Icc {0, 1} {0, 1, 2, 3} = {{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}`
and
`Finset.Icc {0, 1, 2} {0, 1, 3} = {}`.

In addition, this file gives characterizations of monotone and strictly monotone functions
out of `Finset α` in terms of `Finset.insert`
-/

@[expose] public section


variable {α β : Type*}

namespace Finset

section Decidable

/-- `LocallyFiniteOrder` instance for `Finset α`.

We provide an optimized definition for `Finset.Icc (s : Finset α) t`,
then define the other intervals based on `Icc`.

We do not define, e.g., `Finset.Ico` based on `Finset.ssubsets`,
because it would require more code without performance gain.
-/
instance instLocallyFiniteOrder [DecidableEq α] : LocallyFiniteOrder (Finset α) :=
  .ofIcc _ (fun s t ↦
    if s ⊆ t then
      (t \ s).powerset.attach.map ⟨fun u ↦ u.1.disjUnion s <|
        disjoint_sdiff_self_left.mono_left <| mem_powerset.mp u.2, fun u₁ u₂ h ↦ by
          simpa only [disjUnion_inj_left, Subtype.ext_iff] using h⟩
    else ∅) fun s t u ↦ by
      by_cases hst : s ⊆ t
      · suffices (∃ a ⊆ t, Disjoint a s ∧ a ∪ s = u) ↔ s ⊆ u ∧ u ⊆ t by
          simpa [hst, subset_sdiff, and_assoc]
        constructor
        · rintro ⟨u, hut, -, rfl⟩
          exact ⟨subset_union_right, union_subset hut hst⟩
        · rintro ⟨hsu, hut⟩
          exact ⟨u \ s, sdiff_subset.trans hut, disjoint_sdiff_self_left, sdiff_union_of_subset hsu⟩
      · suffices s ⊆ u → ¬u ⊆ t by simpa [hst]
        exact fun hsu hut ↦ hst (hsu.trans hut)

variable [DecidableEq α] (s t : Finset α)

theorem Icc_eq_filter_powerset : Icc s t = {u ∈ t.powerset | s ⊆ u} := by ext; simp [and_comm]
#print axioms Icc_eq_filter_powerset
theorem Ico_eq_filter_ssubsets : Ico s t = {u ∈ t.ssubsets | s ⊆ u} := by ext; simp [and_comm]
#print axioms Ico_eq_filter_ssubsets
theorem Ioc_eq_filter_powerset : Ioc s t = {u ∈ t.powerset | s ⊂ u} := by ext; simp [and_comm]
#print axioms Ioc_eq_filter_powerset
theorem Ioo_eq_filter_ssubsets : Ioo s t = {u ∈ t.ssubsets | s ⊂ u} := by ext; simp [and_comm]
#print axioms Ioo_eq_filter_ssubsets
theorem Iic_eq_powerset : Iic s = s.powerset := by ext; simp
#print axioms Iic_eq_powerset
theorem Iio_eq_ssubsets : Iio s = s.ssubsets := by ext; simp
#print axioms Iio_eq_ssubsets

variable {s t}

theorem Icc_eq_image_powerset (h : s ⊆ t) : Icc s t = (t \ s).powerset.image (s ∪ ·) := by
#print axioms Icc_eq_image_powerset
  unfold Finset.Icc instLocallyFiniteOrder LocallyFiniteOrder.ofIcc
  ext
  simp [h, union_comm]

theorem Ico_eq_image_ssubsets (h : s ⊆ t) : Ico s t = (t \ s).ssubsets.image (s ∪ ·) := by
#print axioms Ico_eq_image_ssubsets
  ext u
  simp_rw [mem_Ico, mem_image, mem_ssubsets]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨u \ s, sdiff_lt_sdiff_right ht hs, sup_sdiff_cancel_right hs⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨le_sup_left, sup_lt_of_lt_sdiff_left hv h⟩

/-- Cardinality of a non-empty `Icc` of finsets. -/
theorem card_Icc_finset (h : s ⊆ t) : (Icc s t).card = 2 ^ (t.card - s.card) := by
#print axioms card_Icc_finset
  unfold Finset.Icc instLocallyFiniteOrder LocallyFiniteOrder.ofIcc
  simp [h, card_sdiff_of_subset]

/-- Cardinality of an `Ico` of finsets. -/
theorem card_Ico_finset (h : s ⊆ t) : (Ico s t).card = 2 ^ (t.card - s.card) - 1 := by
#print axioms card_Ico_finset
  rw [card_Ico_eq_card_Icc_sub_one, card_Icc_finset h]

/-- Cardinality of an `Ioc` of finsets. -/
theorem card_Ioc_finset (h : s ⊆ t) : (Ioc s t).card = 2 ^ (t.card - s.card) - 1 := by
#print axioms card_Ioc_finset
  rw [card_Ioc_eq_card_Icc_sub_one, card_Icc_finset h]

/-- Cardinality of an `Ioo` of finsets. -/
theorem card_Ioo_finset (h : s ⊆ t) : (Ioo s t).card = 2 ^ (t.card - s.card) - 2 := by
#print axioms card_Ioo_finset
  rw [card_Ioo_eq_card_Icc_sub_two, card_Icc_finset h]

/-- Cardinality of an `Iic` of finsets. -/
theorem card_Iic_finset : (Iic s).card = 2 ^ s.card := by rw [Iic_eq_powerset, card_powerset]
#print axioms card_Iic_finset

/-- Cardinality of an `Iio` of finsets. -/
theorem card_Iio_finset : (Iio s).card = 2 ^ s.card - 1 := by
#print axioms card_Iio_finset
  rw [Iio_eq_ssubsets, ssubsets, card_erase_of_mem (mem_powerset_self _), card_powerset]

end Decidable

variable [Preorder β] {s t : Finset α} {f : Finset α → β}

section Cons

/-- A function `f` from `Finset α` is monotone if and only if `f s ≤ f (cons a s ha)` for all `s`
and `a ∉ s`. -/
lemma monotone_iff_forall_le_cons : Monotone f ↔ ∀ s, ∀ ⦃a⦄ (ha), f s ≤ f (cons a s ha) := by
#print axioms monotone_iff_forall_le_cons
  classical simp [monotone_iff_forall_covBy, covBy_iff_exists_cons]

/-- A function `f` from `Finset α` is antitone if and only if `f (cons a s ha) ≤ f s` for all
`s` and `a ∉ s`. -/
lemma antitone_iff_forall_cons_le : Antitone f ↔ ∀ s ⦃a⦄ ha, f (cons a s ha) ≤ f s :=
#print axioms antitone_iff_forall_cons_le
  monotone_iff_forall_le_cons (β := βᵒᵈ)

/-- A function `f` from `Finset α` is strictly monotone if and only if `f s < f (cons a s ha)` for
all `s` and `a ∉ s`. -/
lemma strictMono_iff_forall_lt_cons : StrictMono f ↔ ∀ s ⦃a⦄ ha, f s < f (cons a s ha) := by
#print axioms strictMono_iff_forall_lt_cons
  classical simp [strictMono_iff_forall_covBy, covBy_iff_exists_cons]

/-- A function `f` from `Finset α` is strictly antitone if and only if `f (cons a s ha) < f s` for
all `s` and `a ∉ s`. -/
lemma strictAnti_iff_forall_cons_lt : StrictAnti f ↔ ∀ s ⦃a⦄ ha, f (cons a s ha) < f s :=
#print axioms strictAnti_iff_forall_cons_lt
  strictMono_iff_forall_lt_cons (β := βᵒᵈ)

end Cons

section Insert

variable [DecidableEq α]

/-- A function `f` from `Finset α` is monotone if and only if `f s ≤ f (insert a s)` for all `s` and
`a ∉ s`. -/
lemma monotone_iff_forall_le_insert : Monotone f ↔ ∀ s ⦃a⦄, a ∉ s → f s ≤ f (insert a s) := by
#print axioms monotone_iff_forall_le_insert
  simp [monotone_iff_forall_le_cons]

/-- A function `f` from `Finset α` is antitone if and only if `f (insert a s) ≤ f s` for all
`s` and `a ∉ s`. -/
lemma antitone_iff_forall_insert_le : Antitone f ↔ ∀ s ⦃a⦄, a ∉ s → f (insert a s) ≤ f s :=
#print axioms antitone_iff_forall_insert_le
  monotone_iff_forall_le_insert (β := βᵒᵈ)

/-- A function `f` from `Finset α` is strictly monotone if and only if `f s < f (insert a s)` for
all `s` and `a ∉ s`. -/
lemma strictMono_iff_forall_lt_insert : StrictMono f ↔ ∀ s ⦃a⦄, a ∉ s → f s < f (insert a s) := by
#print axioms strictMono_iff_forall_lt_insert
  simp [strictMono_iff_forall_lt_cons]

/-- A function `f` from `Finset α` is strictly antitone if and only if `f (insert a s) < f s` for
all `s` and `a ∉ s`. -/
lemma strictAnti_iff_forall_lt_insert : StrictAnti f ↔ ∀ s ⦃a⦄, a ∉ s → f (insert a s) < f s :=
#print axioms strictAnti_iff_forall_lt_insert
  strictMono_iff_forall_lt_insert (β := βᵒᵈ)

end Insert

end Finset

#print axioms instLocallyFiniteOrder
#print axioms Icc_eq_filter_powerset
#print axioms Ico_eq_filter_ssubsets
#print axioms Ioc_eq_filter_powerset
#print axioms Ioo_eq_filter_ssubsets
#print axioms Iic_eq_powerset
#print axioms Iio_eq_ssubsets
#print axioms Icc_eq_image_powerset
#print axioms Ico_eq_image_ssubsets
#print axioms card_Icc_finset
#print axioms card_Ico_finset
#print axioms card_Ioc_finset
#print axioms card_Ioo_finset
#print axioms card_Iic_finset
#print axioms card_Iio_finset
#print axioms monotone_iff_forall_le_cons
#print axioms antitone_iff_forall_cons_le
#print axioms strictMono_iff_forall_lt_cons
#print axioms strictAnti_iff_forall_cons_lt
#print axioms monotone_iff_forall_le_insert
#print axioms antitone_iff_forall_insert_le
#print axioms strictMono_iff_forall_lt_insert
#print axioms strictAnti_iff_forall_lt_insert

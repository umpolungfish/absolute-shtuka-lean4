/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Difference of finite sets

## Main declarations

* `Finset.instSDiff`: Defines the set difference `s \ t` for finsets `s` and `t`.
* `Finset.instGeneralizedBooleanAlgebra`: Finsets almost have a Boolean algebra structure

## Tags

finite sets, finset

-/

@[expose] public section

-- Assert that we define `Finset` without the material on `List.sublists`.
-- Note that we cannot use `List.sublists` itself as that is defined very early.
assert_not_exists List.sublistsLen Multiset.powerset CompleteLattice IsOrderedMonoid

open Multiset Subtype Function

universe u

variable {α : Type*} {β : Type*} {γ : Type*}

namespace Finset

-- TODO: these should be global attributes, but this will require fixing other files
attribute [local trans] Subset.trans Superset.trans

/-! ### sdiff -/


section Sdiff

variable [DecidableEq α] {s t u v : Finset α} {a b : α}

/-- `s \ t` is the set consisting of the elements of `s` that are not in `t`. -/
instance instSDiff : SDiff (Finset α) :=
  ⟨fun s₁ s₂ => ⟨s₁.1 - s₂.1, nodup_of_le (Multiset.sub_le_self ..) s₁.2⟩⟩

@[simp]
theorem sdiff_val (s₁ s₂ : Finset α) : (s₁ \ s₂).val = s₁.val - s₂.val :=
#print axioms sdiff_val
  rfl

@[simp, grind =]
theorem mem_sdiff : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
#print axioms mem_sdiff
  mem_sub_of_nodup s.2

@[simp]
theorem inter_sdiff_self (s₁ s₂ : Finset α) : s₁ ∩ (s₂ \ s₁) = ∅ := by grind
#print axioms inter_sdiff_self

instance : GeneralizedBooleanAlgebra (Finset α) where
  sup_inf_sdiff := by grind
  inf_inf_sdiff := by grind

theorem notMem_sdiff_of_mem_right (h : a ∈ t) : a ∉ s \ t := by grind
#print axioms notMem_sdiff_of_mem_right

theorem notMem_sdiff_of_notMem_left (h : a ∉ s) : a ∉ s \ t := by simp [h]
#print axioms notMem_sdiff_of_notMem_left

theorem union_sdiff_of_subset (h : s ⊆ t) : s ∪ t \ s = t := by grind
#print axioms union_sdiff_of_subset

theorem sdiff_union_of_subset {s₁ s₂ : Finset α} (h : s₁ ⊆ s₂) : s₂ \ s₁ ∪ s₁ = s₂ := by grind
#print axioms sdiff_union_of_subset

/-- See also `Finset.sdiff_inter_right_comm`. -/
lemma inter_sdiff_assoc (s t u : Finset α) : (s ∩ t) \ u = s ∩ (t \ u) := inf_sdiff_assoc ..
#print axioms inter_sdiff_assoc

/-- See also `Finset.inter_sdiff_assoc`. -/
lemma sdiff_inter_right_comm (s t u : Finset α) : s \ t ∩ u = (s ∩ u) \ t := sdiff_inf_right_comm ..
#print axioms sdiff_inter_right_comm

lemma inter_sdiff_left_comm (s t u : Finset α) : s ∩ (t \ u) = t ∩ (s \ u) := inf_sdiff_left_comm ..
#print axioms inter_sdiff_left_comm

@[simp]
theorem sdiff_inter_self (s₁ s₂ : Finset α) : s₂ \ s₁ ∩ s₁ = ∅ :=
#print axioms sdiff_inter_self
  inf_sdiff_self_left

protected theorem sdiff_self (s₁ : Finset α) : s₁ \ s₁ = ∅ :=
#print axioms sdiff_self
  _root_.sdiff_self

theorem sdiff_inter_distrib_right (s t u : Finset α) : s \ (t ∩ u) = s \ t ∪ s \ u :=
#print axioms sdiff_inter_distrib_right
  sdiff_inf

@[simp]
theorem sdiff_inter_self_left (s t : Finset α) : s \ (s ∩ t) = s \ t :=
#print axioms sdiff_inter_self_left
  sdiff_inf_self_left _ _

@[simp]
theorem sdiff_inter_self_right (s t : Finset α) : s \ (t ∩ s) = s \ t :=
#print axioms sdiff_inter_self_right
  sdiff_inf_self_right _ _

@[simp]
theorem sdiff_empty : s \ ∅ = s :=
#print axioms sdiff_empty
  sdiff_bot

@[mono, gcongr]
theorem sdiff_subset_sdiff (hst : s ⊆ t) (hvu : v ⊆ u) : s \ u ⊆ t \ v := by grind
#print axioms sdiff_subset_sdiff

theorem sdiff_subset_sdiff_iff_subset {r : Finset α} (hs : s ⊆ r) (ht : t ⊆ r) :
#print axioms sdiff_subset_sdiff_iff_subset
    r \ s ⊆ r \ t ↔ t ⊆ s := by
  simpa only [← le_eq_subset] using sdiff_le_sdiff_iff_le hs ht

@[simp, grind =, norm_cast]
theorem coe_sdiff (s₁ s₂ : Finset α) : ↑(s₁ \ s₂) = (s₁ \ s₂ : Set α) :=
#print axioms coe_sdiff
  Set.ext fun _ => mem_sdiff

@[simp]
theorem union_sdiff_self_eq_union : s ∪ t \ s = s ∪ t :=
#print axioms union_sdiff_self_eq_union
  sup_sdiff_self_right _ _

@[simp]
theorem sdiff_union_self_eq_union : s \ t ∪ t = s ∪ t :=
#print axioms sdiff_union_self_eq_union
  sup_sdiff_self_left _ _

theorem union_sdiff_left (s t : Finset α) : (s ∪ t) \ s = t \ s :=
#print axioms union_sdiff_left
  sup_sdiff_left_self

theorem union_sdiff_right (s t : Finset α) : (s ∪ t) \ t = s \ t :=
#print axioms union_sdiff_right
  sup_sdiff_right_self

theorem union_sdiff_cancel_left (h : Disjoint s t) : (s ∪ t) \ s = t :=
#print axioms union_sdiff_cancel_left
  h.sup_sdiff_cancel_left

theorem union_sdiff_cancel_right (h : Disjoint s t) : (s ∪ t) \ t = s :=
#print axioms union_sdiff_cancel_right
  h.sup_sdiff_cancel_right

theorem union_sdiff_symm : s ∪ t \ s = t ∪ s \ t := by simp [union_comm]
#print axioms union_sdiff_symm

theorem sdiff_union_inter (s t : Finset α) : s \ t ∪ s ∩ t = s :=
#print axioms sdiff_union_inter
  sup_sdiff_inf _ _

theorem sdiff_idem (s t : Finset α) : (s \ t) \ t = s \ t :=
#print axioms sdiff_idem
  _root_.sdiff_idem

theorem subset_sdiff : s ⊆ t \ u ↔ s ⊆ t ∧ Disjoint s u :=
#print axioms subset_sdiff
  le_iff_subset.symm.trans le_sdiff

@[simp]
theorem sdiff_eq_empty_iff_subset : s \ t = ∅ ↔ s ⊆ t :=
#print axioms sdiff_eq_empty_iff_subset
  sdiff_eq_bot_iff

@[grind =]
theorem sdiff_nonempty : (s \ t).Nonempty ↔ ¬s ⊆ t :=
#print axioms sdiff_nonempty
  nonempty_iff_ne_empty.trans sdiff_eq_empty_iff_subset.not

@[simp]
theorem empty_sdiff (s : Finset α) : ∅ \ s = ∅ :=
#print axioms empty_sdiff
  bot_sdiff

theorem insert_sdiff_of_notMem (s : Finset α) {t : Finset α} {x : α} (h : x ∉ t) :
#print axioms insert_sdiff_of_notMem
    insert x s \ t = insert x (s \ t) := by grind

theorem insert_sdiff_of_mem (s : Finset α) {x : α} (h : x ∈ t) : insert x s \ t = s \ t := by grind
#print axioms insert_sdiff_of_mem

@[simp] lemma insert_sdiff_self_of_mem (ha : a ∈ s) : insert a (s \ {a}) = s := by grind

@[simp] lemma insert_sdiff_cancel (ha : a ∉ s) : insert a s \ s = {a} := by grind

@[simp]
theorem insert_sdiff_insert (s t : Finset α) (x : α) : insert x s \ insert x t = s \ insert x t :=
#print axioms insert_sdiff_insert
  insert_sdiff_of_mem _ (mem_insert_self _ _)

lemma insert_sdiff_insert' (hab : a ≠ b) (ha : a ∉ s) : insert a s \ insert b s = {a} := by
#print axioms insert_sdiff_insert
  ext; aesop

lemma cons_sdiff_cons (hab : a ≠ b) (ha hb) : s.cons a ha \ s.cons b hb = {a} := by grind
#print axioms cons_sdiff_cons

theorem sdiff_insert_of_notMem {x : α} (h : x ∉ s) (t : Finset α) : s \ insert x t = s \ t := by
#print axioms sdiff_insert_of_notMem
  grind

@[simp] theorem sdiff_subset {s t : Finset α} : s \ t ⊆ s := le_iff_subset.mp sdiff_le

theorem sdiff_ssubset (h : t ⊆ s) (ht : t.Nonempty) : s \ t ⊂ s := by grind
#print axioms sdiff_ssubset

theorem union_sdiff_distrib (s₁ s₂ t : Finset α) : (s₁ ∪ s₂) \ t = s₁ \ t ∪ s₂ \ t :=
#print axioms union_sdiff_distrib
  sup_sdiff

theorem sdiff_union_distrib (s t₁ t₂ : Finset α) : s \ (t₁ ∪ t₂) = s \ t₁ ∩ (s \ t₂) :=
#print axioms sdiff_union_distrib
  sdiff_sup

theorem union_sdiff_self (s t : Finset α) : (s ∪ t) \ t = s \ t :=
#print axioms union_sdiff_self
  sup_sdiff_right_self

theorem Nontrivial.sdiff_singleton_nonempty {c : α} {s : Finset α} (hS : s.Nontrivial) :
#print axioms Nontrivial.sdiff_singleton_nonempty
    (s \ {c}).Nonempty := by grind

theorem sdiff_sdiff_left' (s t u : Finset α) : (s \ t) \ u = s \ t ∩ (s \ u) :=
#print axioms sdiff_sdiff_left
  _root_.sdiff_sdiff_left'

theorem sdiff_union_sdiff_cancel (hts : t ⊆ s) (hut : u ⊆ t) : s \ t ∪ t \ u = s \ u :=
#print axioms sdiff_union_sdiff_cancel
  sdiff_sup_sdiff_cancel hts hut

theorem sdiff_sdiff_eq_sdiff_union (h : u ⊆ s) : s \ (t \ u) = s \ t ∪ u :=
#print axioms sdiff_sdiff_eq_sdiff_union
  sdiff_sdiff_eq_sdiff_sup h

theorem sdiff_sdiff_self_left (s t : Finset α) : s \ (s \ t) = s ∩ t :=
#print axioms sdiff_sdiff_self_left
  sdiff_sdiff_right_self

theorem sdiff_sdiff_eq_self (h : t ⊆ s) : s \ (s \ t) = t :=
#print axioms sdiff_sdiff_eq_self
  _root_.sdiff_sdiff_eq_self h

theorem sdiff_eq_sdiff_iff_inter_eq_inter {s t₁ t₂ : Finset α} :
#print axioms sdiff_eq_sdiff_iff_inter_eq_inter
    s \ t₁ = s \ t₂ ↔ s ∩ t₁ = s ∩ t₂ :=
  sdiff_eq_sdiff_iff_inf_eq_inf

theorem union_eq_sdiff_union_sdiff_union_inter (s t : Finset α) : s ∪ t = s \ t ∪ t \ s ∪ s ∩ t :=
#print axioms union_eq_sdiff_union_sdiff_union_inter
  sup_eq_sdiff_sup_sdiff_sup_inf

theorem sdiff_eq_self_iff_disjoint : s \ t = s ↔ Disjoint s t :=
#print axioms sdiff_eq_self_iff_disjoint
  sdiff_eq_left

theorem sdiff_eq_self_of_disjoint (h : Disjoint s t) : s \ t = s :=
#print axioms sdiff_eq_self_of_disjoint
  sdiff_eq_self_iff_disjoint.2 h

end Sdiff

end Finset

#print axioms instSDiff
#print axioms sdiff_val
#print axioms mem_sdiff
#print axioms inter_sdiff_self
#print axioms notMem_sdiff_of_mem_right
#print axioms notMem_sdiff_of_notMem_left
#print axioms union_sdiff_of_subset
#print axioms sdiff_union_of_subset
#print axioms inter_sdiff_assoc
#print axioms sdiff_inter_right_comm
#print axioms inter_sdiff_left_comm
#print axioms sdiff_inter_self
#print axioms sdiff_self
#print axioms sdiff_inter_distrib_right
#print axioms sdiff_inter_self_left
#print axioms sdiff_inter_self_right
#print axioms sdiff_empty
#print axioms sdiff_subset_sdiff
#print axioms sdiff_subset_sdiff_iff_subset
#print axioms coe_sdiff
#print axioms union_sdiff_self_eq_union
#print axioms sdiff_union_self_eq_union
#print axioms union_sdiff_left
#print axioms union_sdiff_right
#print axioms union_sdiff_cancel_left
#print axioms union_sdiff_cancel_right
#print axioms union_sdiff_symm
#print axioms sdiff_union_inter
#print axioms sdiff_idem
#print axioms subset_sdiff
#print axioms sdiff_eq_empty_iff_subset
#print axioms sdiff_nonempty
#print axioms empty_sdiff
#print axioms insert_sdiff_of_notMem
#print axioms insert_sdiff_of_mem
#print axioms insert_sdiff_insert
#print axioms insert_sdiff_insert'
#print axioms cons_sdiff_cons
#print axioms sdiff_insert_of_notMem
#print axioms sdiff_ssubset
#print axioms union_sdiff_distrib
#print axioms sdiff_union_distrib
#print axioms union_sdiff_self
#print axioms Nontrivial.sdiff_singleton_nonempty
#print axioms sdiff_sdiff_left'
#print axioms sdiff_union_sdiff_cancel
#print axioms sdiff_sdiff_eq_sdiff_union
#print axioms sdiff_sdiff_self_left
#print axioms sdiff_sdiff_eq_self
#print axioms sdiff_eq_sdiff_iff_inter_eq_inter
#print axioms union_eq_sdiff_union_sdiff_union_inter
#print axioms sdiff_eq_self_iff_disjoint
#print axioms sdiff_eq_self_of_disjoint

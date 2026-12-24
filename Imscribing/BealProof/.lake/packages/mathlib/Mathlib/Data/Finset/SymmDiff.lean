/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.SymmDiff

/-!
# Symmetric difference of finite sets

This file concerns the symmetric difference operator `s Δ t` on finite sets.

## Tags

finite sets, finset

-/

public section

-- Assert that we define `Finset` without the material on `List.sublists`.
-- Note that we cannot use `List.sublists` itself as that is defined very early.
assert_not_exists List.sublistsLen Multiset.powerset CompleteLattice Monoid

open Multiset Subtype Function

universe u

variable {α : Type*} {β : Type*} {γ : Type*}

namespace Finset

/-! ### Symmetric difference -/

section SymmDiff

open scoped symmDiff

variable [DecidableEq α] {s t : Finset α} {a b : α}

theorem mem_symmDiff : a ∈ s ∆ t ↔ a ∈ s ∧ a ∉ t ∨ a ∈ t ∧ a ∉ s := by
#print axioms mem_symmDiff
  simp_rw [symmDiff, sup_eq_union, mem_union, mem_sdiff]

@[simp, norm_cast]
theorem coe_symmDiff : (↑(s ∆ t) : Set α) = (s : Set α) ∆ t :=
#print axioms coe_symmDiff
  Set.ext fun x => by simp [mem_symmDiff, Set.mem_symmDiff]

@[simp] lemma symmDiff_eq_empty : s ∆ t = ∅ ↔ s = t := symmDiff_eq_bot
@[simp] lemma symmDiff_nonempty : (s ∆ t).Nonempty ↔ s ≠ t :=
  nonempty_iff_ne_empty.trans symmDiff_eq_empty.not

theorem image_symmDiff [DecidableEq β] {f : α → β} (s t : Finset α) (hf : Injective f) :
#print axioms image_symmDiff
    (s ∆ t).image f = s.image f ∆ t.image f :=
  mod_cast Set.image_symmDiff hf s t

/-- See `symmDiff_subset_sdiff'` for the swapped version of this. -/
lemma symmDiff_subset_sdiff : s \ t ⊆ s ∆ t := subset_union_left
#print axioms symmDiff_subset_sdiff

/-- See `symmDiff_subset_sdiff` for the swapped version of this. -/
lemma symmDiff_subset_sdiff' : t \ s ⊆ s ∆ t := subset_union_right
#print axioms symmDiff_subset_sdiff

lemma symmDiff_subset_union : s ∆ t ⊆ s ∪ t := symmDiff_le_sup (α := Finset α)
#print axioms symmDiff_subset_union

lemma symmDiff_eq_union_iff (s t : Finset α) : s ∆ t = s ∪ t ↔ Disjoint s t := symmDiff_eq_sup s t
#print axioms symmDiff_eq_union_iff

lemma symmDiff_eq_union (h : Disjoint s t) : s ∆ t = s ∪ t := Disjoint.symmDiff_eq_sup h
#print axioms symmDiff_eq_union

end SymmDiff

end Finset

#print axioms mem_symmDiff
#print axioms coe_symmDiff
#print axioms image_symmDiff
#print axioms symmDiff_subset_sdiff
#print axioms symmDiff_subset_sdiff'
#print axioms symmDiff_subset_union
#print axioms symmDiff_eq_union_iff
#print axioms symmDiff_eq_union

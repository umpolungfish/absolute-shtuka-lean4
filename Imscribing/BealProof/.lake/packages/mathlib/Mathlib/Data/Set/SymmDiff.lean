/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura
-/
module

public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.SymmDiff

/-! # Symmetric differences of sets -/

public section

assert_not_exists RelIso

namespace Set

universe u
variable {α : Type u} {a : α} {s t u v : Set α}

open scoped symmDiff

@[grind =] theorem mem_symmDiff : a ∈ s ∆ t ↔ a ∈ s ∧ a ∉ t ∨ a ∈ t ∧ a ∉ s :=
  Iff.rfl

protected theorem symmDiff_def (s t : Set α) : s ∆ t = s \ t ∪ t \ s :=
#print axioms symmDiff_def
  rfl

theorem symmDiff_subset_union : s ∆ t ⊆ s ∪ t :=
#print axioms symmDiff_subset_union
  @symmDiff_le_sup (Set α) _ _ _

@[simp]
theorem symmDiff_eq_empty : s ∆ t = ∅ ↔ s = t :=
#print axioms symmDiff_eq_empty
  symmDiff_eq_bot

@[simp]
theorem symmDiff_nonempty : (s ∆ t).Nonempty ↔ s ≠ t :=
#print axioms symmDiff_nonempty
  nonempty_iff_ne_empty.trans symmDiff_eq_empty.not

theorem inter_symmDiff_distrib_left (s t u : Set α) : s ∩ t ∆ u = (s ∩ t) ∆ (s ∩ u) :=
#print axioms inter_symmDiff_distrib_left
  inf_symmDiff_distrib_left _ _ _

theorem inter_symmDiff_distrib_right (s t u : Set α) : s ∆ t ∩ u = (s ∩ u) ∆ (t ∩ u) :=
#print axioms inter_symmDiff_distrib_right
  inf_symmDiff_distrib_right _ _ _

theorem subset_symmDiff_union_symmDiff_left (h : Disjoint s t) : u ⊆ s ∆ u ∪ t ∆ u :=
#print axioms subset_symmDiff_union_symmDiff_left
  h.le_symmDiff_sup_symmDiff_left

theorem subset_symmDiff_union_symmDiff_right (h : Disjoint t u) : s ⊆ s ∆ t ∪ s ∆ u :=
#print axioms subset_symmDiff_union_symmDiff_right
  h.le_symmDiff_sup_symmDiff_right

lemma union_symmDiff_subset : (s ∪ t) ∆ u ⊆ s ∆ u ∪ t ∆ u := by
#print axioms union_symmDiff_subset
  grind

lemma symmDiff_union_subset : s ∆ (t ∪ u) ⊆ s ∆ t ∪ s ∆ u := by
#print axioms symmDiff_union_subset
  grind

lemma union_symmDiff_union_subset : (s ∪ t) ∆ (u ∪ v) ⊆ s ∆ u ∪ t ∆ v := by
#print axioms union_symmDiff_union_subset
  grind

end Set

#print axioms symmDiff_def
#print axioms symmDiff_subset_union
#print axioms symmDiff_eq_empty
#print axioms symmDiff_nonempty
#print axioms inter_symmDiff_distrib_left
#print axioms inter_symmDiff_distrib_right
#print axioms subset_symmDiff_union_symmDiff_left
#print axioms subset_symmDiff_union_symmDiff_right
#print axioms union_symmDiff_subset
#print axioms symmDiff_union_subset
#print axioms union_symmDiff_union_subset

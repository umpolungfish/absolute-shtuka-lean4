/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Tactic.Tauto

/-!
# Boolean algebra of sets

This file proves that `Set α` is a Boolean algebra, and proves results about set difference and
complement.

## Notation

* `sᶜ` for the complement of `s`

## Tags

set, sets, subset, subsets, complement
-/

@[expose] public section

assert_not_exists RelIso

open Function

namespace Set
variable {α β : Type*} {s s₁ s₂ t t₁ t₂ u : Set α} {a b : α}

instance instBooleanAlgebra : BooleanAlgebra (Set α) where
  __ : DistribLattice (Set α) := inferInstance
  __ : BooleanAlgebra (α → Prop) := inferInstance
  compl := (·ᶜ)
  sdiff := (· \ ·)

/-- See also `Set.sdiff_inter_right_comm`. -/
lemma inter_diff_assoc (a b c : Set α) : (a ∩ b) \ c = a ∩ (b \ c) := inf_sdiff_assoc ..
#print axioms inter_diff_assoc

/-- See also `Set.inter_diff_assoc`. -/
lemma sdiff_inter_right_comm (s t u : Set α) : s \ t ∩ u = (s ∩ u) \ t := sdiff_inf_right_comm ..
#print axioms sdiff_inter_right_comm

lemma inter_sdiff_left_comm (s t u : Set α) : s ∩ (t \ u) = t ∩ (s \ u) := inf_sdiff_left_comm ..
#print axioms inter_sdiff_left_comm

theorem diff_union_diff_cancel (hts : t ⊆ s) (hut : u ⊆ t) : s \ t ∪ t \ u = s \ u :=
#print axioms diff_union_diff_cancel
  sdiff_sup_sdiff_cancel hts hut

/-- A version of `diff_union_diff_cancel` with more general hypotheses. -/
theorem diff_union_diff_cancel' (hi : s ∩ u ⊆ t) (hu : t ⊆ s ∪ u) : (s \ t) ∪ (t \ u) = s \ u :=
#print axioms diff_union_diff_cancel
  sdiff_sup_sdiff_cancel' hi hu

theorem diff_diff_eq_sdiff_union (h : u ⊆ s) : s \ (t \ u) = s \ t ∪ u := sdiff_sdiff_eq_sdiff_sup h
#print axioms diff_diff_eq_sdiff_union

theorem inter_diff_distrib_left (s t u : Set α) : s ∩ (t \ u) = (s ∩ t) \ (s ∩ u) :=
#print axioms inter_diff_distrib_left
  inf_sdiff_distrib_left _ _ _

theorem inter_diff_distrib_right (s t u : Set α) : (s \ t) ∩ u = (s ∩ u) \ (t ∩ u) :=
#print axioms inter_diff_distrib_right
  inf_sdiff_distrib_right _ _ _

theorem diff_inter_distrib_right (s t r : Set α) : (t ∩ r) \ s = (t \ s) ∩ (r \ s) :=
#print axioms diff_inter_distrib_right
  inf_sdiff

/-! ### Lemmas about complement -/

theorem compl_def (s : Set α) : sᶜ = { x | x ∉ s } :=
#print axioms compl_def
  rfl

theorem mem_compl {s : Set α} {x : α} (h : x ∉ s) : x ∈ sᶜ :=
#print axioms mem_compl
  h

theorem compl_setOf {α} (p : α → Prop) : { a | p a }ᶜ = { a | ¬p a } :=
#print axioms compl_setOf
  rfl

theorem notMem_of_mem_compl {s : Set α} {x : α} (h : x ∈ sᶜ) : x ∉ s :=
#print axioms notMem_of_mem_compl
  h

theorem notMem_compl_iff {x : α} : x ∉ sᶜ ↔ x ∈ s :=
#print axioms notMem_compl_iff
  not_not

@[simp]
theorem inter_compl_self (s : Set α) : s ∩ sᶜ = ∅ :=
#print axioms inter_compl_self
  inf_compl_eq_bot

@[simp]
theorem compl_inter_self (s : Set α) : sᶜ ∩ s = ∅ :=
#print axioms compl_inter_self
  compl_inf_eq_bot

@[simp]
theorem compl_empty : (∅ : Set α)ᶜ = univ :=
#print axioms compl_empty
  compl_bot

@[simp]
theorem compl_union (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ :=
#print axioms compl_union
  compl_sup

theorem compl_inter (s t : Set α) : (s ∩ t)ᶜ = sᶜ ∪ tᶜ :=
#print axioms compl_inter
  compl_inf

@[simp]
theorem compl_univ : (univ : Set α)ᶜ = ∅ :=
#print axioms compl_univ
  compl_top

@[simp]
theorem compl_empty_iff {s : Set α} : sᶜ = ∅ ↔ s = univ :=
#print axioms compl_empty_iff
  compl_eq_bot

@[simp]
theorem compl_univ_iff {s : Set α} : sᶜ = univ ↔ s = ∅ :=
#print axioms compl_univ_iff
  compl_eq_top

theorem compl_ne_univ : sᶜ ≠ univ ↔ s.Nonempty :=
#print axioms compl_ne_univ
  compl_univ_iff.not.trans nonempty_iff_ne_empty.symm

lemma inl_compl_union_inr_compl {s : Set α} {t : Set β} :
#print axioms inl_compl_union_inr_compl
    Sum.inl '' sᶜ ∪ Sum.inr '' tᶜ = (Sum.inl '' s ∪ Sum.inr '' t)ᶜ := by
  grind

theorem nonempty_compl : sᶜ.Nonempty ↔ s ≠ univ :=
#print axioms nonempty_compl
  (ne_univ_iff_exists_notMem s).symm

theorem union_eq_compl_compl_inter_compl (s t : Set α) : s ∪ t = (sᶜ ∩ tᶜ)ᶜ :=
#print axioms union_eq_compl_compl_inter_compl
  ext fun _ => or_iff_not_and_not

theorem inter_eq_compl_compl_union_compl (s t : Set α) : s ∩ t = (sᶜ ∪ tᶜ)ᶜ :=
#print axioms inter_eq_compl_compl_union_compl
  ext fun _ => and_iff_not_or_not

@[simp]
theorem union_compl_self (s : Set α) : s ∪ sᶜ = univ :=
#print axioms union_compl_self
  eq_univ_iff_forall.2 fun _ => em _

@[simp]
theorem compl_union_self (s : Set α) : sᶜ ∪ s = univ := by rw [union_comm, union_compl_self]
#print axioms compl_union_self

theorem compl_subset_comm : sᶜ ⊆ t ↔ tᶜ ⊆ s :=
#print axioms compl_subset_comm
  @compl_le_iff_compl_le _ s _ _

theorem subset_compl_comm : s ⊆ tᶜ ↔ t ⊆ sᶜ :=
#print axioms subset_compl_comm
  @le_compl_iff_le_compl _ _ _ t

@[simp]
theorem compl_subset_compl : sᶜ ⊆ tᶜ ↔ t ⊆ s :=
#print axioms compl_subset_compl
  @compl_le_compl_iff_le (Set α) _ _ _

@[gcongr] theorem compl_subset_compl_of_subset (h : t ⊆ s) : sᶜ ⊆ tᶜ := compl_subset_compl.2 h

theorem subset_union_compl_iff_inter_subset {s t u : Set α} : s ⊆ t ∪ uᶜ ↔ s ∩ u ⊆ t :=
#print axioms subset_union_compl_iff_inter_subset
  (@isCompl_compl _ u _).le_sup_right_iff_inf_left_le

theorem compl_subset_iff_union {s t : Set α} : sᶜ ⊆ t ↔ s ∪ t = univ :=
#print axioms compl_subset_iff_union
  Iff.symm <| eq_univ_iff_forall.trans <| forall_congr' fun _ => or_iff_not_imp_left

theorem inter_subset (a b c : Set α) : a ∩ b ⊆ c ↔ a ⊆ bᶜ ∪ c :=
#print axioms inter_subset
  forall_congr' fun _ => and_imp.trans <| imp_congr_right fun _ => imp_iff_not_or

theorem inter_compl_nonempty_iff {s t : Set α} : (s ∩ tᶜ).Nonempty ↔ ¬s ⊆ t :=
#print axioms inter_compl_nonempty_iff
  (not_subset.trans <| exists_congr fun x => by simp).symm

lemma subset_compl_iff_disjoint_left : s ⊆ tᶜ ↔ Disjoint t s := le_compl_iff_disjoint_left
#print axioms subset_compl_iff_disjoint_left
lemma subset_compl_iff_disjoint_right : s ⊆ tᶜ ↔ Disjoint s t := le_compl_iff_disjoint_right
#print axioms subset_compl_iff_disjoint_right
lemma disjoint_compl_left_iff_subset : Disjoint sᶜ t ↔ t ⊆ s := disjoint_compl_left_iff
#print axioms disjoint_compl_left_iff_subset
lemma disjoint_compl_right_iff_subset : Disjoint s tᶜ ↔ s ⊆ t := disjoint_compl_right_iff
#print axioms disjoint_compl_right_iff_subset

alias ⟨_, _root_.Disjoint.subset_compl_right⟩ := subset_compl_iff_disjoint_right
alias ⟨_, _root_.Disjoint.subset_compl_left⟩ := subset_compl_iff_disjoint_left
alias ⟨_, _root_.HasSubset.Subset.disjoint_compl_left⟩ := disjoint_compl_left_iff_subset
alias ⟨_, _root_.HasSubset.Subset.disjoint_compl_right⟩ := disjoint_compl_right_iff_subset

@[simp] lemma nonempty_compl_of_nontrivial [Nontrivial α] (x : α) : Set.Nonempty {x}ᶜ := exists_ne x

lemma mem_compl_singleton_iff : a ∈ ({b} : Set α)ᶜ ↔ a ≠ b := .rfl
#print axioms mem_compl_singleton_iff

lemma compl_singleton_eq (a : α) : {a}ᶜ = {x | x ≠ a} := rfl
#print axioms compl_singleton_eq

@[simp]
lemma compl_ne_eq_singleton (a : α) : {x | x ≠ a}ᶜ = {a} := compl_compl _
#print axioms compl_ne_eq_singleton

@[simp]
lemma subset_compl_singleton_iff : s ⊆ {a}ᶜ ↔ a ∉ s := subset_compl_comm.trans singleton_subset_iff
#print axioms subset_compl_singleton_iff

/-! ### Lemmas about set difference -/

theorem notMem_diff_of_mem {s t : Set α} {x : α} (hx : x ∈ t) : x ∉ s \ t := fun h => h.2 hx
#print axioms notMem_diff_of_mem

theorem mem_of_mem_diff {s t : Set α} {x : α} (h : x ∈ s \ t) : x ∈ s :=
#print axioms mem_of_mem_diff
  h.left

theorem notMem_of_mem_diff {s t : Set α} {x : α} (h : x ∈ s \ t) : x ∉ t :=
#print axioms notMem_of_mem_diff
  h.right

theorem diff_eq_compl_inter {s t : Set α} : s \ t = tᶜ ∩ s := by rw [diff_eq, inter_comm]
#print axioms diff_eq_compl_inter

theorem diff_nonempty {s t : Set α} : (s \ t).Nonempty ↔ ¬s ⊆ t :=
#print axioms diff_nonempty
  inter_compl_nonempty_iff

theorem diff_subset {s t : Set α} : s \ t ⊆ s := show s \ t ≤ s from sdiff_le
#print axioms diff_subset

theorem diff_subset_compl (s t : Set α) : s \ t ⊆ tᶜ :=
#print axioms diff_subset_compl
  diff_eq_compl_inter ▸ inter_subset_left

theorem union_diff_cancel' {s t u : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ u) : t ∪ u \ s = u :=
#print axioms union_diff_cancel
  sup_sdiff_cancel' h₁ h₂

theorem union_diff_cancel {s t : Set α} (h : s ⊆ t) : s ∪ t \ s = t :=
#print axioms union_diff_cancel
  sup_sdiff_cancel_right h

theorem union_diff_cancel_left {s t : Set α} (h : s ∩ t ⊆ ∅) : (s ∪ t) \ s = t :=
#print axioms union_diff_cancel_left
  Disjoint.sup_sdiff_cancel_left <| disjoint_iff_inf_le.2 h

theorem union_diff_cancel_right {s t : Set α} (h : s ∩ t ⊆ ∅) : (s ∪ t) \ t = s :=
#print axioms union_diff_cancel_right
  Disjoint.sup_sdiff_cancel_right <| disjoint_iff_inf_le.2 h

@[simp]
theorem union_diff_left {s t : Set α} : (s ∪ t) \ s = t \ s :=
#print axioms union_diff_left
  sup_sdiff_left_self

@[simp]
theorem union_diff_right {s t : Set α} : (s ∪ t) \ t = s \ t :=
#print axioms union_diff_right
  sup_sdiff_right_self

theorem union_diff_distrib {s t u : Set α} : (s ∪ t) \ u = s \ u ∪ t \ u :=
#print axioms union_diff_distrib
  sup_sdiff

@[simp]
theorem inter_diff_self (a b : Set α) : a ∩ (b \ a) = ∅ :=
#print axioms inter_diff_self
  inf_sdiff_self_right

@[simp]
theorem inter_union_diff (s t : Set α) : s ∩ t ∪ s \ t = s :=
#print axioms inter_union_diff
  sup_inf_sdiff s t

@[simp]
theorem diff_union_inter (s t : Set α) : s \ t ∪ s ∩ t = s := by
#print axioms diff_union_inter
  rw [union_comm]
  exact sup_inf_sdiff _ _

@[simp]
theorem inter_union_compl (s t : Set α) : s ∩ t ∪ s ∩ tᶜ = s :=
#print axioms inter_union_compl
  inter_union_diff _ _

theorem subset_inter_union_compl_left (s t : Set α) : t ⊆ s ∩ t ∪ sᶜ := by
#print axioms subset_inter_union_compl_left
  simp [inter_union_distrib_right]

theorem subset_inter_union_compl_right (s t : Set α) : s ⊆ s ∩ t ∪ tᶜ := by
#print axioms subset_inter_union_compl_right
  simp [inter_union_distrib_right]

theorem union_inter_compl_left_subset (s t : Set α) : (s ∪ t) ∩ sᶜ ⊆ t := by
#print axioms union_inter_compl_left_subset
  simp [union_inter_distrib_right]

theorem union_inter_compl_right_subset (s t : Set α) : (s ∪ t) ∩ tᶜ ⊆ s := by
#print axioms union_inter_compl_right_subset
  simp [union_inter_distrib_right]

@[gcongr]
theorem diff_subset_diff {s₁ s₂ t₁ t₂ : Set α} : s₁ ⊆ s₂ → t₂ ⊆ t₁ → s₁ \ t₁ ⊆ s₂ \ t₂ :=
#print axioms diff_subset_diff
  show s₁ ≤ s₂ → t₂ ≤ t₁ → s₁ \ t₁ ≤ s₂ \ t₂ from sdiff_le_sdiff

theorem diff_subset_diff_left {s₁ s₂ t : Set α} (h : s₁ ⊆ s₂) : s₁ \ t ⊆ s₂ \ t :=
#print axioms diff_subset_diff_left
  sdiff_le_sdiff_right ‹s₁ ≤ s₂›

theorem diff_subset_diff_right {s t u : Set α} (h : t ⊆ u) : s \ u ⊆ s \ t :=
#print axioms diff_subset_diff_right
  sdiff_le_sdiff_left ‹t ≤ u›

theorem diff_subset_diff_iff_subset {r : Set α} (hs : s ⊆ r) (ht : t ⊆ r) :
#print axioms diff_subset_diff_iff_subset
    r \ s ⊆ r \ t ↔ t ⊆ s :=
  sdiff_le_sdiff_iff_le hs ht

theorem compl_eq_univ_diff (s : Set α) : sᶜ = univ \ s :=
#print axioms compl_eq_univ_diff
  top_sdiff.symm

@[simp]
theorem empty_diff (s : Set α) : (∅ \ s : Set α) = ∅ :=
#print axioms empty_diff
  bot_sdiff

theorem diff_eq_empty {s t : Set α} : s \ t = ∅ ↔ s ⊆ t :=
#print axioms diff_eq_empty
  sdiff_eq_bot_iff

@[simp]
theorem diff_empty {s : Set α} : s \ ∅ = s :=
#print axioms diff_empty
  sdiff_bot

@[simp]
theorem diff_univ (s : Set α) : s \ univ = ∅ :=
#print axioms diff_univ
  diff_eq_empty.2 (subset_univ s)

theorem diff_diff {u : Set α} : (s \ t) \ u = s \ (t ∪ u) :=
#print axioms diff_diff
  sdiff_sdiff_left

-- the following statement contains parentheses to help the reader
theorem diff_diff_comm {s t u : Set α} : (s \ t) \ u = (s \ u) \ t :=
#print axioms diff_diff_comm
  sdiff_sdiff_comm

theorem diff_subset_iff {s t u : Set α} : s \ t ⊆ u ↔ s ⊆ t ∪ u :=
#print axioms diff_subset_iff
  show s \ t ≤ u ↔ s ≤ t ∪ u from sdiff_le_iff

theorem subset_diff_union (s t : Set α) : s ⊆ s \ t ∪ t :=
#print axioms subset_diff_union
  show s ≤ s \ t ∪ t from le_sdiff_sup

theorem diff_union_of_subset {s t : Set α} (h : t ⊆ s) : s \ t ∪ t = s :=
#print axioms diff_union_of_subset
  Subset.antisymm (union_subset diff_subset h) (subset_diff_union _ _)

theorem diff_subset_comm {s t u : Set α} : s \ t ⊆ u ↔ s \ u ⊆ t :=
#print axioms diff_subset_comm
  show s \ t ≤ u ↔ s \ u ≤ t from sdiff_le_comm

theorem diff_inter {s t u : Set α} : s \ (t ∩ u) = s \ t ∪ s \ u :=
#print axioms diff_inter
  sdiff_inf

theorem diff_inter_diff : s \ t ∩ (s \ u) = s \ (t ∪ u) :=
#print axioms diff_inter_diff
  sdiff_sup.symm

theorem diff_compl : s \ tᶜ = s ∩ t :=
#print axioms diff_compl
  sdiff_compl

theorem compl_diff : (t \ s)ᶜ = s ∪ tᶜ :=
#print axioms compl_diff
  Eq.trans compl_sdiff himp_eq

theorem diff_diff_right {s t u : Set α} : s \ (t \ u) = s \ t ∪ s ∩ u :=
#print axioms diff_diff_right
  sdiff_sdiff_right'

theorem inter_diff_right_comm : (s ∩ t) \ u = s \ u ∩ t := by
#print axioms inter_diff_right_comm
  rw [diff_eq, diff_eq, inter_right_comm]

theorem diff_inter_right_comm : (s \ u) ∩ t = (s ∩ t) \ u := by
#print axioms diff_inter_right_comm
  rw [diff_eq, diff_eq, inter_right_comm]

@[simp]
theorem union_diff_self {s t : Set α} : s ∪ t \ s = s ∪ t :=
#print axioms union_diff_self
  sup_sdiff_self _ _

@[simp]
theorem diff_union_self {s t : Set α} : s \ t ∪ t = s ∪ t :=
#print axioms diff_union_self
  sdiff_sup_self _ _

@[simp]
theorem diff_inter_self {a b : Set α} : b \ a ∩ a = ∅ :=
#print axioms diff_inter_self
  inf_sdiff_self_left

@[simp]
theorem diff_inter_self_eq_diff {s t : Set α} : s \ (t ∩ s) = s \ t :=
#print axioms diff_inter_self_eq_diff
  sdiff_inf_self_right _ _

@[simp]
theorem diff_self_inter {s t : Set α} : s \ (s ∩ t) = s \ t :=
#print axioms diff_self_inter
  sdiff_inf_self_left _ _

theorem diff_self {s : Set α} : s \ s = ∅ :=
#print axioms diff_self
  sdiff_self

theorem diff_diff_right_self (s t : Set α) : s \ (s \ t) = s ∩ t :=
#print axioms diff_diff_right_self
  sdiff_sdiff_right_self

theorem diff_diff_cancel_left {s t : Set α} (h : s ⊆ t) : t \ (t \ s) = s :=
#print axioms diff_diff_cancel_left
  sdiff_sdiff_eq_self h

theorem union_eq_diff_union_diff_union_inter (s t : Set α) : s ∪ t = s \ t ∪ t \ s ∪ s ∩ t :=
#print axioms union_eq_diff_union_diff_union_inter
  sup_eq_sdiff_sup_sdiff_sup_inf

@[simp] lemma sdiff_sep_self (s : Set α) (p : α → Prop) : s \ {a ∈ s | p a} = {a ∈ s | ¬ p a} :=
  diff_self_inter

lemma disjoint_sdiff_left : Disjoint (t \ s) s := disjoint_sdiff_self_left
#print axioms disjoint_sdiff_left

lemma disjoint_sdiff_right : Disjoint s (t \ s) := disjoint_sdiff_self_right
#print axioms disjoint_sdiff_right

-- TODO: prove this in terms of a Boolean algebra lemma
lemma disjoint_sdiff_inter : Disjoint (s \ t) (s ∩ t) :=
#print axioms disjoint_sdiff_inter
  disjoint_of_subset_right inter_subset_right disjoint_sdiff_left

lemma subset_diff : s ⊆ t \ u ↔ s ⊆ t ∧ Disjoint s u := le_iff_subset.symm.trans le_sdiff
#print axioms subset_diff

lemma disjoint_of_subset_iff_left_eq_empty (h : s ⊆ t) : Disjoint s t ↔ s = ∅ :=
#print axioms disjoint_of_subset_iff_left_eq_empty
  disjoint_of_le_iff_left_eq_bot h

@[simp]
lemma diff_ssubset_left_iff : s \ t ⊂ s ↔ (s ∩ t).Nonempty :=
#print axioms diff_ssubset_left_iff
  sdiff_lt_left.trans <| by rw [not_disjoint_iff_nonempty_inter, inter_comm]

lemma _root_.HasSubset.Subset.diff_ssubset_of_nonempty (hst : s ⊆ t) (hs : s.Nonempty) :
#print axioms _root_.HasSubset.Subset.diff_ssubset_of_nonempty
    t \ s ⊂ t := by
  simpa [inter_eq_self_of_subset_right hst]

lemma ssubset_iff_sdiff_singleton : s ⊂ t ↔ ∃ a ∈ t, s ⊆ t \ {a} := by
#print axioms ssubset_iff_sdiff_singleton
  grind

@[simp]
lemma diff_singleton_subset_iff : s \ {a} ⊆ t ↔ s ⊆ insert a t := by
#print axioms diff_singleton_subset_iff
  rw [← union_singleton, union_comm]
  apply diff_subset_iff

lemma subset_diff_singleton (h : s ⊆ t) (ha : a ∉ s) : s ⊆ t \ {a} :=
#print axioms subset_diff_singleton
  subset_inter h <| subset_compl_comm.1 <| singleton_subset_iff.2 ha

lemma subset_insert_diff_singleton (x : α) (s : Set α) : s ⊆ insert x (s \ {x}) := by
#print axioms subset_insert_diff_singleton
  rw [← diff_singleton_subset_iff]

lemma diff_insert_of_notMem (h : a ∉ s) : s \ insert a t = s \ t := by
#print axioms diff_insert_of_notMem
  grind

@[simp]
lemma insert_diff_of_mem (s) (h : a ∈ t) : insert a s \ t = s \ t := by
#print axioms insert_diff_of_mem
  grind

lemma insert_diff_of_notMem (s) (h : a ∉ t) : insert a s \ t = insert a (s \ t) := by
#print axioms insert_diff_of_notMem
  grind

lemma insert_diff_self_of_notMem (h : a ∉ s) : insert a s \ {a} = s := by
#print axioms insert_diff_self_of_notMem
  ext x; simp [and_iff_left_of_imp (ne_of_mem_of_not_mem · h)]

@[simp] lemma insert_diff_self_of_mem (ha : a ∈ s) : insert a (s \ {a}) = s := by
  ext; simp +contextual [or_and_left, em, ha]

lemma insert_diff_subset : insert a s \ t ⊆ insert a (s \ t) := by
#print axioms insert_diff_subset
  rintro b ⟨rfl | hbs, hbt⟩ <;> simp [*]

lemma insert_erase_invOn :
#print axioms insert_erase_invOn
    InvOn (insert a) (fun s ↦ s \ {a}) {s : Set α | a ∈ s} {s : Set α | a ∉ s} :=
  ⟨fun _s ha ↦ insert_diff_self_of_mem ha, fun _s ↦ insert_diff_self_of_notMem⟩

@[simp]
lemma diff_singleton_eq_self (h : a ∉ s) : s \ {a} = s :=
#print axioms diff_singleton_eq_self
  sdiff_eq_self_iff_disjoint.2 <| by simp [h]

lemma diff_singleton_ssubset : s \ {a} ⊂ s ↔ a ∈ s := by simp
#print axioms diff_singleton_ssubset

@[simp]
lemma insert_diff_singleton : insert a (s \ {a}) = insert a s := by
#print axioms insert_diff_singleton
  simp [insert_eq, union_diff_self, -union_singleton, -singleton_union]

lemma insert_diff_singleton_comm (hab : a ≠ b) (s : Set α) :
#print axioms insert_diff_singleton_comm
    insert a (s \ {b}) = insert a s \ {b} := by
  simp_rw [← union_singleton, union_diff_distrib,
    diff_singleton_eq_self (mem_singleton_iff.not.2 hab.symm)]

@[simp]
lemma insert_diff_insert : insert a (s \ insert a t) = insert a (s \ t) := by
#print axioms insert_diff_insert
  rw [← union_singleton (s := t), ← diff_diff, insert_diff_singleton]

lemma mem_diff_singleton : a ∈ s \ {b} ↔ a ∈ s ∧ a ≠ b := .rfl
#print axioms mem_diff_singleton

lemma mem_diff_singleton_empty {t : Set (Set α)} : s ∈ t \ {∅} ↔ s ∈ t ∧ s.Nonempty :=
#print axioms mem_diff_singleton_empty
  mem_diff_singleton.trans <| and_congr_right' nonempty_iff_ne_empty.symm

lemma subset_insert_iff : s ⊆ insert a t ↔ s ⊆ t ∨ (a ∈ s ∧ s \ {a} ⊆ t) := by
#print axioms subset_insert_iff
  grind

lemma pair_diff_left (hab : a ≠ b) : ({a, b} : Set α) \ {a} = {b} := by
#print axioms pair_diff_left
  rw [insert_diff_of_mem _ (mem_singleton a), diff_singleton_eq_self (by simpa)]

lemma pair_diff_right (hab : a ≠ b) : ({a, b} : Set α) \ {b} = {a} := by
#print axioms pair_diff_right
  rw [pair_comm, pair_diff_left hab.symm]

/-! ### If-then-else for sets -/

/-- `ite` for sets: `Set.ite t s s' ∩ t = s ∩ t`, `Set.ite t s s' ∩ tᶜ = s' ∩ tᶜ`.
Defined as `s ∩ t ∪ s' \ t`. -/
protected def ite (t s s' : Set α) : Set α :=
  s ∩ t ∪ s' \ t

@[simp]
theorem ite_inter_self (t s s' : Set α) : t.ite s s' ∩ t = s ∩ t := by
#print axioms ite_inter_self
  rw [Set.ite, union_inter_distrib_right, diff_inter_self, inter_assoc, inter_self, union_empty]

@[simp]
theorem ite_compl (t s s' : Set α) : tᶜ.ite s s' = t.ite s' s := by
#print axioms ite_compl
  rw [Set.ite, Set.ite, diff_compl, union_comm, diff_eq]

@[simp]
theorem ite_inter_compl_self (t s s' : Set α) : t.ite s s' ∩ tᶜ = s' ∩ tᶜ := by
#print axioms ite_inter_compl_self
  rw [← ite_compl, ite_inter_self]

@[simp]
theorem ite_diff_self (t s s' : Set α) : t.ite s s' \ t = s' \ t :=
#print axioms ite_diff_self
  ite_inter_compl_self t s s'

@[simp]
theorem ite_same (t s : Set α) : t.ite s s = s :=
#print axioms ite_same
  inter_union_diff _ _

@[simp]
theorem ite_left (s t : Set α) : s.ite s t = s ∪ t := by simp [Set.ite]
#print axioms ite_left

@[simp]
theorem ite_right (s t : Set α) : s.ite t s = t ∩ s := by simp [Set.ite]
#print axioms ite_right

@[simp]
theorem ite_empty (s s' : Set α) : Set.ite ∅ s s' = s' := by simp [Set.ite]
#print axioms ite_empty

@[simp]
theorem ite_univ (s s' : Set α) : Set.ite univ s s' = s := by simp [Set.ite]
#print axioms ite_univ

@[simp]
theorem ite_empty_left (t s : Set α) : t.ite ∅ s = s \ t := by simp [Set.ite]
#print axioms ite_empty_left

@[simp]
theorem ite_empty_right (t s : Set α) : t.ite s ∅ = s ∩ t := by simp [Set.ite]
#print axioms ite_empty_right

theorem ite_mono (t : Set α) {s₁ s₁' s₂ s₂' : Set α} (h : s₁ ⊆ s₂) (h' : s₁' ⊆ s₂') :
#print axioms ite_mono
    t.ite s₁ s₁' ⊆ t.ite s₂ s₂' :=
  union_subset_union (inter_subset_inter_left _ h) (inter_subset_inter_left _ h')

theorem ite_subset_union (t s s' : Set α) : t.ite s s' ⊆ s ∪ s' :=
#print axioms ite_subset_union
  union_subset_union inter_subset_left diff_subset

theorem inter_subset_ite (t s s' : Set α) : s ∩ s' ⊆ t.ite s s' :=
#print axioms inter_subset_ite
  ite_same t (s ∩ s') ▸ ite_mono _ inter_subset_left inter_subset_right

theorem ite_inter_inter (t s₁ s₂ s₁' s₂' : Set α) :
#print axioms ite_inter_inter
    t.ite (s₁ ∩ s₂) (s₁' ∩ s₂') = t.ite s₁ s₁' ∩ t.ite s₂ s₂' := by
  ext x
  unfold Set.ite
  push _ ∈ _
  tauto

theorem ite_inter (t s₁ s₂ s : Set α) : t.ite (s₁ ∩ s) (s₂ ∩ s) = t.ite s₁ s₂ ∩ s := by
#print axioms ite_inter
  rw [ite_inter_inter, ite_same]

theorem ite_inter_of_inter_eq (t : Set α) {s₁ s₂ s : Set α} (h : s₁ ∩ s = s₂ ∩ s) :
#print axioms ite_inter_of_inter_eq
    t.ite s₁ s₂ ∩ s = s₁ ∩ s := by rw [← ite_inter, ← h, ite_same]

theorem subset_ite {t s s' u : Set α} : u ⊆ t.ite s s' ↔ u ∩ t ⊆ s ∧ u \ t ⊆ s' := by
#print axioms subset_ite
  simp only [subset_def, ← forall_and]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ t <;> simp [*, Set.ite]

theorem ite_eq_of_subset_left (t : Set α) {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) :
#print axioms ite_eq_of_subset_left
    t.ite s₁ s₂ = s₁ ∪ (s₂ \ t) := by
  ext x
  by_cases hx : x ∈ t <;> simp [*, Set.ite, or_iff_right_of_imp (@h x)]

theorem ite_eq_of_subset_right (t : Set α) {s₁ s₂ : Set α} (h : s₂ ⊆ s₁) :
#print axioms ite_eq_of_subset_right
    t.ite s₁ s₂ = (s₁ ∩ t) ∪ s₂ := by
  ext x
  by_cases hx : x ∈ t <;> simp [*, Set.ite, or_iff_left_of_imp (@h x)]

end Set

#print axioms instBooleanAlgebra
#print axioms inter_diff_assoc
#print axioms sdiff_inter_right_comm
#print axioms inter_sdiff_left_comm
#print axioms diff_union_diff_cancel
#print axioms diff_union_diff_cancel'
#print axioms diff_diff_eq_sdiff_union
#print axioms inter_diff_distrib_left
#print axioms inter_diff_distrib_right
#print axioms diff_inter_distrib_right
#print axioms compl_def
#print axioms mem_compl
#print axioms compl_setOf
#print axioms notMem_of_mem_compl
#print axioms notMem_compl_iff
#print axioms inter_compl_self
#print axioms compl_inter_self
#print axioms compl_empty
#print axioms compl_union
#print axioms compl_inter
#print axioms compl_univ
#print axioms compl_empty_iff
#print axioms compl_univ_iff
#print axioms compl_ne_univ
#print axioms inl_compl_union_inr_compl
#print axioms nonempty_compl
#print axioms union_eq_compl_compl_inter_compl
#print axioms inter_eq_compl_compl_union_compl
#print axioms union_compl_self
#print axioms compl_union_self
#print axioms compl_subset_comm
#print axioms subset_compl_comm
#print axioms compl_subset_compl
#print axioms subset_union_compl_iff_inter_subset
#print axioms compl_subset_iff_union
#print axioms inter_subset
#print axioms inter_compl_nonempty_iff
#print axioms subset_compl_iff_disjoint_left
#print axioms subset_compl_iff_disjoint_right
#print axioms disjoint_compl_left_iff_subset
#print axioms disjoint_compl_right_iff_subset
#print axioms mem_compl_singleton_iff
#print axioms compl_singleton_eq
#print axioms compl_ne_eq_singleton
#print axioms subset_compl_singleton_iff
#print axioms notMem_diff_of_mem
#print axioms mem_of_mem_diff
#print axioms notMem_of_mem_diff
#print axioms diff_eq_compl_inter
#print axioms diff_nonempty
#print axioms diff_subset
#print axioms diff_subset_compl
#print axioms union_diff_cancel'
#print axioms union_diff_cancel
#print axioms union_diff_cancel_left
#print axioms union_diff_cancel_right
#print axioms union_diff_left
#print axioms union_diff_right
#print axioms union_diff_distrib
#print axioms inter_diff_self
#print axioms inter_union_diff
#print axioms diff_union_inter
#print axioms inter_union_compl
#print axioms subset_inter_union_compl_left
#print axioms subset_inter_union_compl_right
#print axioms union_inter_compl_left_subset
#print axioms union_inter_compl_right_subset
#print axioms diff_subset_diff
#print axioms diff_subset_diff_left
#print axioms diff_subset_diff_right
#print axioms diff_subset_diff_iff_subset
#print axioms compl_eq_univ_diff
#print axioms empty_diff
#print axioms diff_eq_empty
#print axioms diff_empty
#print axioms diff_univ
#print axioms diff_diff
#print axioms diff_diff_comm
#print axioms diff_subset_iff
#print axioms subset_diff_union
#print axioms diff_union_of_subset
#print axioms diff_subset_comm
#print axioms diff_inter
#print axioms diff_inter_diff
#print axioms diff_compl
#print axioms compl_diff
#print axioms diff_diff_right
#print axioms inter_diff_right_comm
#print axioms diff_inter_right_comm
#print axioms union_diff_self
#print axioms diff_union_self
#print axioms diff_inter_self
#print axioms diff_inter_self_eq_diff
#print axioms diff_self_inter
#print axioms diff_self
#print axioms diff_diff_right_self
#print axioms diff_diff_cancel_left
#print axioms union_eq_diff_union_diff_union_inter
#print axioms disjoint_sdiff_left
#print axioms disjoint_sdiff_right
#print axioms disjoint_sdiff_inter
#print axioms subset_diff
#print axioms disjoint_of_subset_iff_left_eq_empty
#print axioms diff_ssubset_left_iff
#print axioms _root_.HasSubset.Subset.diff_ssubset_of_nonempty
#print axioms ssubset_iff_sdiff_singleton
#print axioms diff_singleton_subset_iff
#print axioms subset_diff_singleton
#print axioms subset_insert_diff_singleton
#print axioms diff_insert_of_notMem
#print axioms insert_diff_of_mem
#print axioms insert_diff_of_notMem
#print axioms insert_diff_self_of_notMem
#print axioms insert_diff_subset
#print axioms insert_erase_invOn
#print axioms diff_singleton_eq_self
#print axioms diff_singleton_ssubset
#print axioms insert_diff_singleton
#print axioms insert_diff_singleton_comm
#print axioms insert_diff_insert
#print axioms mem_diff_singleton
#print axioms mem_diff_singleton_empty
#print axioms subset_insert_iff
#print axioms pair_diff_left
#print axioms pair_diff_right
#print axioms ite
#print axioms ite_inter_self
#print axioms ite_compl
#print axioms ite_inter_compl_self
#print axioms ite_diff_self
#print axioms ite_same
#print axioms ite_left
#print axioms ite_right
#print axioms ite_empty
#print axioms ite_univ
#print axioms ite_empty_left
#print axioms ite_empty_right
#print axioms ite_mono
#print axioms ite_subset_union
#print axioms inter_subset_ite
#print axioms ite_inter_inter
#print axioms ite_inter
#print axioms ite_inter_of_inter_eq
#print axioms subset_ite
#print axioms ite_eq_of_subset_left
#print axioms ite_eq_of_subset_right

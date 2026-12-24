/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.ByContra

/-!
# Subsingleton

Defines the predicate `Subsingleton s : Prop`, saying that `s` has at most one element.

Also defines `Nontrivial s : Prop` : the predicate saying that `s` has at least two distinct
elements.

-/

@[expose] public section

assert_not_exists HeytingAlgebra RelIso

open Function

universe u v

namespace Set

/-! ### Subsingleton -/

section Subsingleton

variable {α : Type u} {a : α} {s t : Set α}

/-- A set `s` is a `Subsingleton` if it has at most one element. -/
protected def Subsingleton (s : Set α) : Prop :=
  ∀ ⦃x⦄ (_ : x ∈ s) ⦃y⦄ (_ : y ∈ s), x = y

theorem Subsingleton.anti (ht : t.Subsingleton) (hst : s ⊆ t) : s.Subsingleton := fun _ hx _ hy =>
#print axioms Subsingleton.anti
  ht (hst hx) (hst hy)

theorem Subsingleton.eq_singleton_of_mem (hs : s.Subsingleton) {x : α} (hx : x ∈ s) : s = {x} :=
#print axioms Subsingleton.eq_singleton_of_mem
  ext fun _ => ⟨fun hy => hs hx hy ▸ mem_singleton _, fun hy => (eq_of_mem_singleton hy).symm ▸ hx⟩

@[simp]
theorem subsingleton_empty : (∅ : Set α).Subsingleton := fun _ => False.elim
#print axioms subsingleton_empty

@[simp]
theorem subsingleton_singleton {a} : ({a} : Set α).Subsingleton := fun _ hx _ hy =>
#print axioms subsingleton_singleton
  (eq_of_mem_singleton hx).symm ▸ (eq_of_mem_singleton hy).symm ▸ rfl

theorem subsingleton_of_subset_singleton (h : s ⊆ {a}) : s.Subsingleton :=
#print axioms subsingleton_of_subset_singleton
  subsingleton_singleton.anti h

theorem subsingleton_of_forall_eq (a : α) (h : ∀ b ∈ s, b = a) : s.Subsingleton := fun _ hb _ hc =>
#print axioms subsingleton_of_forall_eq
  (h _ hb).trans (h _ hc).symm

theorem subsingleton_iff_singleton {x} (hx : x ∈ s) : s.Subsingleton ↔ s = {x} :=
#print axioms subsingleton_iff_singleton
  ⟨fun h => h.eq_singleton_of_mem hx, fun h => h.symm ▸ subsingleton_singleton⟩

theorem Subsingleton.eq_empty_or_singleton (hs : s.Subsingleton) : s = ∅ ∨ ∃ x, s = {x} :=
#print axioms Subsingleton.eq_empty_or_singleton
  s.eq_empty_or_nonempty.elim Or.inl fun ⟨x, hx⟩ => Or.inr ⟨x, hs.eq_singleton_of_mem hx⟩

theorem Subsingleton.induction_on {p : Set α → Prop} (hs : s.Subsingleton) (he : p ∅)
#print axioms Subsingleton.induction_on
    (h₁ : ∀ x, p {x}) : p s := by
  rcases hs.eq_empty_or_singleton with (rfl | ⟨x, rfl⟩)
  exacts [he, h₁ _]

theorem subsingleton_univ [Subsingleton α] : (univ : Set α).Subsingleton := fun x _ y _ =>
#print axioms subsingleton_univ
  Subsingleton.elim x y

theorem subsingleton_of_univ_subsingleton (h : (univ : Set α).Subsingleton) : Subsingleton α :=
#print axioms subsingleton_of_univ_subsingleton
  ⟨fun a b => h (mem_univ a) (mem_univ b)⟩

@[simp]
theorem subsingleton_univ_iff : (univ : Set α).Subsingleton ↔ Subsingleton α :=
#print axioms subsingleton_univ_iff
  ⟨subsingleton_of_univ_subsingleton, fun h => @subsingleton_univ _ h⟩

lemma Subsingleton.inter_singleton : (s ∩ {a}).Subsingleton :=
#print axioms Subsingleton.inter_singleton
  Set.subsingleton_of_subset_singleton Set.inter_subset_right

lemma Subsingleton.singleton_inter : ({a} ∩ s).Subsingleton :=
#print axioms Subsingleton.singleton_inter
  Set.subsingleton_of_subset_singleton Set.inter_subset_left

lemma subsingleton_of_subsingleton_inter_left (h : (s ∪ t).Subsingleton) :
#print axioms subsingleton_of_subsingleton_inter_left
    s.Subsingleton :=
  fun _ h₁ _ h₂ ↦ h (.inl h₁) (.inl h₂)

lemma subsingleton_of_subsingleton_inter_right (h : (s ∪ t).Subsingleton) :
#print axioms subsingleton_of_subsingleton_inter_right
    t.Subsingleton :=
  fun _ h₁ _ h₂ ↦ h (.inr h₁) (.inr h₂)

theorem subsingleton_of_subsingleton [Subsingleton α] {s : Set α} : s.Subsingleton :=
#print axioms subsingleton_of_subsingleton
  subsingleton_univ.anti (subset_univ s)

theorem subsingleton_isTop (α : Type*) [PartialOrder α] : { x : α | IsTop x }.Subsingleton :=
#print axioms subsingleton_isTop
  fun x hx _ hy => hx.isMax.eq_of_le (hy x)

theorem subsingleton_isBot (α : Type*) [PartialOrder α] : { x : α | IsBot x }.Subsingleton :=
#print axioms subsingleton_isBot
  fun x hx _ hy => hx.isMin.eq_of_ge (hy x)

theorem exists_eq_singleton_iff_nonempty_subsingleton :
#print axioms exists_eq_singleton_iff_nonempty_subsingleton
    (∃ a : α, s = {a}) ↔ s.Nonempty ∧ s.Subsingleton := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨singleton_nonempty a, subsingleton_singleton⟩
  · exact h.2.eq_empty_or_singleton.resolve_left h.1.ne_empty

theorem eq_empty_or_singleton_of_subsingleton [Subsingleton α] (s : Set α) :
#print axioms eq_empty_or_singleton_of_subsingleton
    s = ∅ ∨ ∃ a, s = {a} :=
  subsingleton_of_subsingleton.eq_empty_or_singleton

theorem eq_empty_or_singleton_of_unique [Unique α] (s : Set α) :
#print axioms eq_empty_or_singleton_of_unique
    s = ∅ ∨ s = {default} :=
  s.eq_empty_or_singleton_of_subsingleton.imp_right fun ⟨a, ha⟩ => Unique.eq_default a ▸ ha

/-- `s`, coerced to a type, is a subsingleton type if and only if `s` is a subsingleton set. -/
@[simp, norm_cast]
theorem subsingleton_coe (s : Set α) : Subsingleton s ↔ s.Subsingleton := by
#print axioms subsingleton_coe
  constructor
  · refine fun h => fun a ha b hb => ?_
    exact SetCoe.ext_iff.2 (@Subsingleton.elim s h ⟨a, ha⟩ ⟨b, hb⟩)
  · exact fun h => Subsingleton.intro fun a b => SetCoe.ext (h a.property b.property)

theorem Subsingleton.coe_sort {s : Set α} : s.Subsingleton → Subsingleton s :=
#print axioms Subsingleton.coe_sort
  s.subsingleton_coe.2

/-- The `coe_sort` of a set `s` in a subsingleton type is a subsingleton.
For the corresponding result for `Subtype`, see `subtype.subsingleton`. -/
instance subsingleton_coe_of_subsingleton [Subsingleton α] {s : Set α} : Subsingleton s := by
  rw [s.subsingleton_coe]
  exact subsingleton_of_subsingleton

lemma Subsingleton.denselyOrdered {s : Set α} [LT α] (hs : s.Subsingleton) :
#print axioms Subsingleton.denselyOrdered
    DenselyOrdered s :=
  have := (subsingleton_coe _).mpr hs
  ⟨fun _ _ h ↦ ⟨_, h.trans_eq (Subsingleton.elim _ _), h⟩⟩

end Subsingleton

/-! ### Nontrivial -/

section Nontrivial

variable {α : Type u} {a : α} {s t : Set α}

/-- A set `s` is `Set.Nontrivial` if it has at least two distinct elements. -/
protected def Nontrivial (s : Set α) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y

theorem nontrivial_of_mem_mem_ne {x y} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : s.Nontrivial :=
#print axioms nontrivial_of_mem_mem_ne
  ⟨x, hx, y, hy, hxy⟩

/-- Extract witnesses from s.nontrivial. This function might be used instead of case analysis on the
argument. Note that it makes a proof depend on the classical.choice axiom. -/
protected noncomputable def Nontrivial.choose (hs : s.Nontrivial) : α × α :=
  (Exists.choose hs, hs.choose_spec.right.choose)

protected theorem Nontrivial.choose_fst_mem (hs : s.Nontrivial) : hs.choose.fst ∈ s :=
#print axioms Nontrivial.choose_fst_mem
  hs.choose_spec.left

protected theorem Nontrivial.choose_snd_mem (hs : s.Nontrivial) : hs.choose.snd ∈ s :=
#print axioms Nontrivial.choose_snd_mem
  hs.choose_spec.right.choose_spec.left

protected theorem Nontrivial.choose_fst_ne_choose_snd (hs : s.Nontrivial) :
#print axioms Nontrivial.choose_fst_ne_choose_snd
    hs.choose.fst ≠ hs.choose.snd :=
  hs.choose_spec.right.choose_spec.right

theorem Nontrivial.mono (hs : s.Nontrivial) (hst : s ⊆ t) : t.Nontrivial :=
#print axioms Nontrivial.mono
  let ⟨x, hx, y, hy, hxy⟩ := hs
  ⟨x, hst hx, y, hst hy, hxy⟩

theorem nontrivial_pair {x y} (hxy : x ≠ y) : ({x, y} : Set α).Nontrivial :=
#print axioms nontrivial_pair
  ⟨x, mem_insert _ _, y, mem_insert_of_mem _ (mem_singleton _), hxy⟩

theorem nontrivial_of_pair_subset {x y} (hxy : x ≠ y) (h : {x, y} ⊆ s) : s.Nontrivial :=
#print axioms nontrivial_of_pair_subset
  (nontrivial_pair hxy).mono h

theorem Nontrivial.pair_subset (hs : s.Nontrivial) : ∃ x y, x ≠ y ∧ {x, y} ⊆ s :=
#print axioms Nontrivial.pair_subset
  let ⟨x, hx, y, hy, hxy⟩ := hs
  ⟨x, y, hxy, insert_subset hx <| singleton_subset_iff.2 hy⟩

theorem nontrivial_iff_pair_subset : s.Nontrivial ↔ ∃ x y, x ≠ y ∧ {x, y} ⊆ s :=
#print axioms nontrivial_iff_pair_subset
  ⟨Nontrivial.pair_subset, fun H =>
    let ⟨_, _, hxy, h⟩ := H
    nontrivial_of_pair_subset hxy h⟩

theorem nontrivial_of_exists_ne {x} (hx : x ∈ s) (h : ∃ y ∈ s, y ≠ x) : s.Nontrivial :=
#print axioms nontrivial_of_exists_ne
  let ⟨y, hy, hyx⟩ := h
  ⟨y, hy, x, hx, hyx⟩

theorem Nontrivial.exists_ne (hs : s.Nontrivial) (z) : ∃ x ∈ s, x ≠ z := by
#print axioms Nontrivial.exists_ne
  by_contra! H
  rcases hs with ⟨x, hx, y, hy, hxy⟩
  rw [H x hx, H y hy] at hxy
  exact hxy rfl

theorem nontrivial_iff_exists_ne {x} (hx : x ∈ s) : s.Nontrivial ↔ ∃ y ∈ s, y ≠ x :=
#print axioms nontrivial_iff_exists_ne
  ⟨fun H => H.exists_ne _, nontrivial_of_exists_ne hx⟩

theorem nontrivial_of_lt [Preorder α] {x y} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
#print axioms nontrivial_of_lt
    s.Nontrivial :=
  ⟨x, hx, y, hy, ne_of_lt hxy⟩

theorem nontrivial_of_exists_lt [Preorder α]
#print axioms nontrivial_of_exists_lt
    (H : ∃ᵉ (x ∈ s) (y ∈ s), x < y) : s.Nontrivial :=
  let ⟨_, hx, _, hy, hxy⟩ := H
  nontrivial_of_lt hx hy hxy

theorem Nontrivial.exists_lt [LinearOrder α] (hs : s.Nontrivial) : ∃ᵉ (x ∈ s) (y ∈ s), x < y :=
#print axioms Nontrivial.exists_lt
  let ⟨x, hx, y, hy, hxy⟩ := hs
  Or.elim (lt_or_gt_of_ne hxy) (fun H => ⟨x, hx, y, hy, H⟩) fun H => ⟨y, hy, x, hx, H⟩

theorem nontrivial_iff_exists_lt [LinearOrder α] :
#print axioms nontrivial_iff_exists_lt
    s.Nontrivial ↔ ∃ᵉ (x ∈ s) (y ∈ s), x < y :=
  ⟨Nontrivial.exists_lt, nontrivial_of_exists_lt⟩

protected theorem Nontrivial.nonempty (hs : s.Nontrivial) : s.Nonempty :=
#print axioms Nontrivial.nonempty
  let ⟨x, hx, _⟩ := hs
  ⟨x, hx⟩

protected theorem Nontrivial.ne_empty (hs : s.Nontrivial) : s ≠ ∅ :=
#print axioms Nontrivial.ne_empty
  hs.nonempty.ne_empty

theorem Nontrivial.not_subset_empty (hs : s.Nontrivial) : ¬s ⊆ ∅ :=
#print axioms Nontrivial.not_subset_empty
  hs.nonempty.not_subset_empty

@[simp]
theorem not_nontrivial_empty : ¬(∅ : Set α).Nontrivial := fun h => h.ne_empty rfl
#print axioms not_nontrivial_empty

@[simp]
theorem not_nontrivial_singleton {x} : ¬({x} : Set α).Nontrivial := fun H => by
#print axioms not_nontrivial_singleton
  rw [nontrivial_iff_exists_ne (mem_singleton x)] at H
  let ⟨y, hy, hya⟩ := H
  exact hya (mem_singleton_iff.1 hy)

theorem Nontrivial.ne_singleton {x} (hs : s.Nontrivial) : s ≠ {x} := fun H => by
#print axioms Nontrivial.ne_singleton
  rw [H] at hs
  exact not_nontrivial_singleton hs

theorem Nontrivial.not_subset_singleton {x} (hs : s.Nontrivial) : ¬s ⊆ {x} :=
#print axioms Nontrivial.not_subset_singleton
  (not_congr subset_singleton_iff_eq).2 (not_or_intro hs.ne_empty hs.ne_singleton)

theorem nontrivial_univ [Nontrivial α] : (univ : Set α).Nontrivial :=
#print axioms nontrivial_univ
  let ⟨x, y, hxy⟩ := exists_pair_ne α
  ⟨x, mem_univ _, y, mem_univ _, hxy⟩

theorem nontrivial_of_univ_nontrivial (h : (univ : Set α).Nontrivial) : Nontrivial α :=
#print axioms nontrivial_of_univ_nontrivial
  let ⟨x, _, y, _, hxy⟩ := h
  ⟨⟨x, y, hxy⟩⟩

@[simp]
theorem nontrivial_univ_iff : (univ : Set α).Nontrivial ↔ Nontrivial α :=
#print axioms nontrivial_univ_iff
  ⟨nontrivial_of_univ_nontrivial, fun h => @nontrivial_univ _ h⟩

@[simp]
theorem singleton_ne_univ [Nontrivial α] (a : α) : {a} ≠ univ :=
#print axioms singleton_ne_univ
  fun h ↦ nontrivial_univ.not_subset_singleton h.superset

@[simp]
theorem singleton_ssubset_univ [Nontrivial α] (a : α) : {a} ⊂ univ :=
#print axioms singleton_ssubset_univ
  ssubset_univ_iff.mpr <| singleton_ne_univ a

theorem nontrivial_of_nontrivial (hs : s.Nontrivial) : Nontrivial α :=
#print axioms nontrivial_of_nontrivial
  let ⟨x, _, y, _, hxy⟩ := hs
  ⟨⟨x, y, hxy⟩⟩

/-- `s`, coerced to a type, is a nontrivial type if and only if `s` is a nontrivial set. -/
@[simp, norm_cast]
theorem nontrivial_coe_sort {s : Set α} : Nontrivial s ↔ s.Nontrivial := by
#print axioms nontrivial_coe_sort
  simp [← nontrivial_univ_iff, Set.Nontrivial]

alias ⟨_, Nontrivial.coe_sort⟩ := nontrivial_coe_sort

/-- A type with a set `s` whose `coe_sort` is a nontrivial type is nontrivial.
For the corresponding result for `Subtype`, see `Subtype.nontrivial_iff_exists_ne`. -/
theorem nontrivial_of_nontrivial_coe (hs : Nontrivial s) : Nontrivial α :=
#print axioms nontrivial_of_nontrivial_coe
  nontrivial_of_nontrivial <| nontrivial_coe_sort.1 hs

theorem nontrivial_mono {α : Type*} {s t : Set α} (hst : s ⊆ t) (hs : Nontrivial s) :
#print axioms nontrivial_mono
    Nontrivial t :=
  Nontrivial.coe_sort <| (nontrivial_coe_sort.1 hs).mono hst

@[simp, push]
theorem not_subsingleton_iff : ¬s.Subsingleton ↔ s.Nontrivial := by
#print axioms not_subsingleton_iff
  simp_rw [Set.Subsingleton, Set.Nontrivial, not_forall, exists_prop]

@[simp, push]
theorem not_nontrivial_iff : ¬s.Nontrivial ↔ s.Subsingleton :=
#print axioms not_nontrivial_iff
  Iff.not_left not_subsingleton_iff.symm

alias ⟨_, Subsingleton.not_nontrivial⟩ := not_nontrivial_iff

alias ⟨_, Nontrivial.not_subsingleton⟩ := not_subsingleton_iff

protected lemma subsingleton_or_nontrivial (s : Set α) : s.Subsingleton ∨ s.Nontrivial := by
#print axioms subsingleton_or_nontrivial
  simp [or_iff_not_imp_right]

lemma eq_singleton_or_nontrivial (ha : a ∈ s) : s = {a} ∨ s.Nontrivial := by
#print axioms eq_singleton_or_nontrivial
  rw [← subsingleton_iff_singleton ha]; exact s.subsingleton_or_nontrivial

lemma nontrivial_iff_ne_singleton (ha : a ∈ s) : s.Nontrivial ↔ s ≠ {a} :=
#print axioms nontrivial_iff_ne_singleton
  ⟨Nontrivial.ne_singleton, (eq_singleton_or_nontrivial ha).resolve_left⟩

lemma Nonempty.exists_eq_singleton_or_nontrivial : s.Nonempty → (∃ a, s = {a}) ∨ s.Nontrivial :=
#print axioms Nonempty.exists_eq_singleton_or_nontrivial
  fun ⟨a, ha⟩ ↦ (eq_singleton_or_nontrivial ha).imp_left <| Exists.intro a

theorem univ_eq_true_false : univ = ({True, False} : Set Prop) :=
#print axioms univ_eq_true_false
  Eq.symm <| eq_univ_of_forall fun x => by
    rw [mem_insert_iff, mem_singleton_iff]
    exact Classical.propComplete x

@[simp]
theorem univ_set_of_isEmpty [IsEmpty α] : @univ (Set α) = {∅} :=
#print axioms univ_set_of_isEmpty
  subset_antisymm (fun S hS ↦ by simp [Set.eq_empty_of_isEmpty S]) (by simp)

@[simp]
theorem univ_set_eq_singleton_empty_iff : @Set.univ (Set α) = {∅} ↔ IsEmpty α := by
#print axioms univ_set_eq_singleton_empty_iff
  refine ⟨fun h ↦ ?_, fun _ ↦ by simp⟩
  suffices @univ α ∈ univ by aesop
  simp

end Nontrivial
section Monotonicity

/-! ### Monotonicity on singletons -/

variable {α : Type u} {β : Type v} {a : α} {s : Set α} [Preorder α] [Preorder β] (f : α → β)

protected theorem Subsingleton.monotoneOn (h : s.Subsingleton) : MonotoneOn f s :=
#print axioms Subsingleton.monotoneOn
  fun _ ha _ hb _ => (congr_arg _ (h ha hb)).le

protected theorem Subsingleton.antitoneOn (h : s.Subsingleton) : AntitoneOn f s :=
#print axioms Subsingleton.antitoneOn
  fun _ ha _ hb _ => (congr_arg _ (h hb ha)).le

protected theorem Subsingleton.strictMonoOn (h : s.Subsingleton) : StrictMonoOn f s :=
#print axioms Subsingleton.strictMonoOn
  fun _ ha _ hb hlt => (hlt.ne (h ha hb)).elim

protected theorem Subsingleton.strictAntiOn (h : s.Subsingleton) : StrictAntiOn f s :=
#print axioms Subsingleton.strictAntiOn
  fun _ ha _ hb hlt => (hlt.ne (h ha hb)).elim

@[simp]
theorem monotoneOn_singleton : MonotoneOn f {a} :=
#print axioms monotoneOn_singleton
  subsingleton_singleton.monotoneOn f

@[simp]
theorem antitoneOn_singleton : AntitoneOn f {a} :=
#print axioms antitoneOn_singleton
  subsingleton_singleton.antitoneOn f

@[simp]
theorem strictMonoOn_singleton : StrictMonoOn f {a} :=
#print axioms strictMonoOn_singleton
  subsingleton_singleton.strictMonoOn f

@[simp]
theorem strictAntiOn_singleton : StrictAntiOn f {a} :=
#print axioms strictAntiOn_singleton
  subsingleton_singleton.strictAntiOn f

end Monotonicity

end Set

#print axioms Subsingleton
#print axioms Subsingleton.anti
#print axioms Subsingleton.eq_singleton_of_mem
#print axioms subsingleton_empty
#print axioms subsingleton_singleton
#print axioms subsingleton_of_subset_singleton
#print axioms subsingleton_of_forall_eq
#print axioms subsingleton_iff_singleton
#print axioms Subsingleton.eq_empty_or_singleton
#print axioms Subsingleton.induction_on
#print axioms subsingleton_univ
#print axioms subsingleton_of_univ_subsingleton
#print axioms subsingleton_univ_iff
#print axioms Subsingleton.inter_singleton
#print axioms Subsingleton.singleton_inter
#print axioms subsingleton_of_subsingleton_inter_left
#print axioms subsingleton_of_subsingleton_inter_right
#print axioms subsingleton_of_subsingleton
#print axioms subsingleton_isTop
#print axioms subsingleton_isBot
#print axioms exists_eq_singleton_iff_nonempty_subsingleton
#print axioms eq_empty_or_singleton_of_subsingleton
#print axioms eq_empty_or_singleton_of_unique
#print axioms subsingleton_coe
#print axioms Subsingleton.coe_sort
#print axioms subsingleton_coe_of_subsingleton
#print axioms Subsingleton.denselyOrdered
#print axioms Nontrivial
#print axioms nontrivial_of_mem_mem_ne
#print axioms Nontrivial.choose
#print axioms Nontrivial.choose_fst_mem
#print axioms Nontrivial.choose_snd_mem
#print axioms Nontrivial.choose_fst_ne_choose_snd
#print axioms Nontrivial.mono
#print axioms nontrivial_pair
#print axioms nontrivial_of_pair_subset
#print axioms Nontrivial.pair_subset
#print axioms nontrivial_iff_pair_subset
#print axioms nontrivial_of_exists_ne
#print axioms Nontrivial.exists_ne
#print axioms nontrivial_iff_exists_ne
#print axioms nontrivial_of_lt
#print axioms nontrivial_of_exists_lt
#print axioms Nontrivial.exists_lt
#print axioms nontrivial_iff_exists_lt
#print axioms Nontrivial.nonempty
#print axioms Nontrivial.ne_empty
#print axioms Nontrivial.not_subset_empty
#print axioms not_nontrivial_empty
#print axioms not_nontrivial_singleton
#print axioms Nontrivial.ne_singleton
#print axioms Nontrivial.not_subset_singleton
#print axioms nontrivial_univ
#print axioms nontrivial_of_univ_nontrivial
#print axioms nontrivial_univ_iff
#print axioms singleton_ne_univ
#print axioms singleton_ssubset_univ
#print axioms nontrivial_of_nontrivial
#print axioms nontrivial_coe_sort
#print axioms nontrivial_of_nontrivial_coe
#print axioms nontrivial_mono
#print axioms not_subsingleton_iff
#print axioms not_nontrivial_iff
#print axioms subsingleton_or_nontrivial
#print axioms eq_singleton_or_nontrivial
#print axioms nontrivial_iff_ne_singleton
#print axioms Nonempty.exists_eq_singleton_or_nontrivial
#print axioms univ_eq_true_false
#print axioms univ_set_of_isEmpty
#print axioms univ_set_eq_singleton_empty_iff
#print axioms Subsingleton.monotoneOn
#print axioms Subsingleton.antitoneOn
#print axioms Subsingleton.strictMonoOn
#print axioms Subsingleton.strictAntiOn
#print axioms monotoneOn_singleton
#print axioms antitoneOn_singleton
#print axioms strictMonoOn_singleton
#print axioms strictAntiOn_singleton

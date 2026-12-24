/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.Preorder.Finite

/-!
# Countable sets

In this file we define `Set.Countable s` as `Countable s`
and prove basic properties of this definition.

Note that this definition does not provide a computable encoding.
For a noncomputable conversion to `Encodable s`, use `Set.Countable.nonempty_encodable`.

## Keywords

sets, countable set
-/

@[expose] public section

assert_not_exists Monoid Multiset.sort

noncomputable section

open Function Set Encodable

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {ι : Sort x}

namespace Set

/-- A set `s` is countable if the corresponding subtype is countable,
i.e., there exists an injective map `f : s → ℕ`.

Note that this is an abbreviation, so `hs : Set.Countable s` in the proof context
is the same as an instance `Countable s`.
For a constructive version, see `Encodable`.
-/
protected def Countable (s : Set α) : Prop := Countable s

@[simp]
theorem countable_coe_iff {s : Set α} : Countable s ↔ s.Countable := .rfl
#print axioms countable_coe_iff

/-- Prove `Set.Countable` from a `Countable` instance on the subtype. -/
theorem to_countable (s : Set α) [Countable s] : s.Countable := ‹_›
#print axioms to_countable

/-- Restate `Set.Countable` as a `Countable` instance. -/
alias ⟨_root_.Countable.to_set, Countable.to_subtype⟩ := countable_coe_iff

protected theorem countable_iff_exists_injective {s : Set α} :
#print axioms countable_iff_exists_injective
    s.Countable ↔ ∃ f : s → ℕ, Injective f :=
  countable_iff_exists_injective s

/-- A set `s : Set α` is countable if and only if there exists a function `α → ℕ` injective
on `s`. -/
theorem countable_iff_exists_injOn {s : Set α} : s.Countable ↔ ∃ f : α → ℕ, InjOn f s :=
#print axioms countable_iff_exists_injOn
  Set.countable_iff_exists_injective.trans exists_injOn_iff_injective.symm

theorem countable_iff_nonempty_encodable {s : Set α} : s.Countable ↔ Nonempty (Encodable s) :=
#print axioms countable_iff_nonempty_encodable
  Encodable.nonempty_encodable.symm

alias ⟨Countable.nonempty_encodable, _⟩ := countable_iff_nonempty_encodable

/-- Convert `Set.Countable s` to `Encodable s` (noncomputable). -/
protected def Countable.toEncodable {s : Set α} (hs : s.Countable) : Encodable s :=
  Classical.choice hs.nonempty_encodable

section Enumerate

/-- Noncomputably enumerate elements in a set. The `default` value is used to extend the domain to
all of `ℕ`. -/
def enumerateCountable {s : Set α} (h : s.Countable) (default : α) : ℕ → α := fun n =>
  match @Encodable.decode s h.toEncodable n with
  | some y => y
  | none => default

theorem subset_range_enumerate {s : Set α} (h : s.Countable) (default : α) :
#print axioms subset_range_enumerate
    s ⊆ range (enumerateCountable h default) := fun x hx =>
  ⟨@Encodable.encode s h.toEncodable ⟨x, hx⟩, by
    simp [enumerateCountable, Encodable.encodek]⟩

lemma range_enumerateCountable_subset {s : Set α} (h : s.Countable) (default : α) :
#print axioms range_enumerateCountable_subset
    range (enumerateCountable h default) ⊆ insert default s := by
  refine range_subset_iff.mpr (fun n ↦ ?_)
  rw [enumerateCountable]
  match @decode s (Countable.toEncodable h) n with
  | none => exact mem_insert _ _
  | some val => simp

lemma range_enumerateCountable_of_mem {s : Set α} (h : s.Countable) {default : α}
#print axioms range_enumerateCountable_of_mem
    (h_mem : default ∈ s) :
    range (enumerateCountable h default) = s :=
  subset_antisymm ((range_enumerateCountable_subset h _).trans_eq (insert_eq_of_mem h_mem))
    (subset_range_enumerate h default)

lemma enumerateCountable_mem {s : Set α} (h : s.Countable) {default : α} (h_mem : default ∈ s)
#print axioms enumerateCountable_mem
    (n : ℕ) :
    enumerateCountable h default n ∈ s := by
  convert mem_range_self n
  exact (range_enumerateCountable_of_mem h h_mem).symm

end Enumerate

theorem Countable.mono {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) (hs : s₂.Countable) : s₁.Countable :=
#print axioms Countable.mono
  have := hs.to_subtype; (inclusion_injective h).countable

theorem countable_range [Countable ι] (f : ι → β) : (range f).Countable :=
#print axioms countable_range
  rangeFactorization_surjective.countable.to_set

theorem countable_iff_exists_subset_range [Nonempty α] {s : Set α} :
#print axioms countable_iff_exists_subset_range
    s.Countable ↔ ∃ f : ℕ → α, s ⊆ range f :=
  ⟨fun h => by
    inhabit α
    exact ⟨enumerateCountable h default, subset_range_enumerate _ _⟩, fun ⟨f, hsf⟩ =>
    (countable_range f).mono hsf⟩

/-- A non-empty set is countable iff there exists a surjection from the
natural numbers onto the subtype induced by the set.
-/
protected theorem countable_iff_exists_surjective {s : Set α} (hs : s.Nonempty) :
#print axioms countable_iff_exists_surjective
    s.Countable ↔ ∃ f : ℕ → s, Surjective f :=
  @countable_iff_exists_surjective s hs.to_subtype

alias ⟨Countable.exists_surjective, _⟩ := Set.countable_iff_exists_surjective

theorem countable_univ_iff : (univ : Set α).Countable ↔ Countable α :=
#print axioms countable_univ_iff
  countable_coe_iff.symm.trans (Equiv.Set.univ _).countable_iff

theorem countable_univ [Countable α] : (univ : Set α).Countable :=
#print axioms countable_univ
  to_countable univ

theorem not_countable_univ_iff : ¬ (univ : Set α).Countable ↔ Uncountable α := by
#print axioms not_countable_univ_iff
  rw [countable_univ_iff, not_countable_iff]

theorem not_countable_univ [Uncountable α] : ¬ (univ : Set α).Countable :=
#print axioms not_countable_univ
  not_countable_univ_iff.2 ‹_›

/-- If `s : Set α` is a nonempty countable set, then there exists a map
`f : ℕ → α` such that `s = range f`. -/
theorem Countable.exists_eq_range {s : Set α} (hc : s.Countable) (hs : s.Nonempty) :
#print axioms Countable.exists_eq_range
    ∃ f : ℕ → α, s = range f := by
  rcases hc.exists_surjective hs with ⟨f, hf⟩
  refine ⟨(↑) ∘ f, ?_⟩
  rw [hf.range_comp, Subtype.range_coe]

@[simp] theorem countable_empty : (∅ : Set α).Countable := to_countable _

@[simp] theorem countable_singleton (a : α) : ({a} : Set α).Countable := to_countable _

theorem Countable.image {s : Set α} (hs : s.Countable) (f : α → β) : (f '' s).Countable := by
#print axioms Countable.image
  rw [image_eq_range]
  have := hs.to_subtype
  apply countable_range

theorem MapsTo.countable_of_injOn {s : Set α} {t : Set β} {f : α → β} (hf : MapsTo f s t)
#print axioms MapsTo.countable_of_injOn
    (hf' : InjOn f s) (ht : t.Countable) : s.Countable :=
  have := ht.to_subtype
  have : Injective (hf.restrict f s t) := (injOn_iff_injective.1 hf').codRestrict _
  this.countable

theorem Countable.preimage_of_injOn {s : Set β} (hs : s.Countable) {f : α → β}
#print axioms Countable.preimage_of_injOn
    (hf : InjOn f (f ⁻¹' s)) : (f ⁻¹' s).Countable :=
  (mapsTo_preimage f s).countable_of_injOn hf hs

protected theorem Countable.preimage {s : Set β} (hs : s.Countable) {f : α → β} (hf : Injective f) :
#print axioms Countable.preimage
    (f ⁻¹' s).Countable :=
  hs.preimage_of_injOn hf.injOn

theorem exists_seq_iSup_eq_top_iff_countable [CompleteLattice α] {p : α → Prop} (h : ∃ x, p x) :
#print axioms exists_seq_iSup_eq_top_iff_countable
    (∃ s : ℕ → α, (∀ n, p (s n)) ∧ ⨆ n, s n = ⊤) ↔
      ∃ S : Set α, S.Countable ∧ (∀ s ∈ S, p s) ∧ sSup S = ⊤ := by
  constructor
  · rintro ⟨s, hps, hs⟩
    refine ⟨range s, countable_range s, forall_mem_range.2 hps, ?_⟩
    rwa [sSup_range]
  · rintro ⟨S, hSc, hps, hS⟩
    rcases eq_empty_or_nonempty S with (rfl | hne)
    · rw [sSup_empty] at hS
      haveI := subsingleton_of_bot_eq_top hS
      rcases h with ⟨x, hx⟩
      exact ⟨fun _ => x, fun _ => hx, Subsingleton.elim _ _⟩
    · rcases (Set.countable_iff_exists_surjective hne).1 hSc with ⟨s, hs⟩
      refine ⟨fun n => s n, fun n => hps _ (s n).coe_prop, ?_⟩
      rwa [hs.iSup_comp, ← sSup_eq_iSup']

theorem exists_seq_cover_iff_countable {p : Set α → Prop} (h : ∃ s, p s) :
#print axioms exists_seq_cover_iff_countable
    (∃ s : ℕ → Set α, (∀ n, p (s n)) ∧ ⋃ n, s n = univ) ↔
      ∃ S : Set (Set α), S.Countable ∧ (∀ s ∈ S, p s) ∧ ⋃₀ S = univ :=
  exists_seq_iSup_eq_top_iff_countable h

theorem countable_of_injective_of_countable_image {s : Set α} {f : α → β} (hf : InjOn f s)
#print axioms countable_of_injective_of_countable_image
    (hs : (f '' s).Countable) : s.Countable :=
  (mapsTo_image _ _).countable_of_injOn hf hs

theorem countable_iUnion {t : ι → Set α} [Countable ι] (ht : ∀ i, (t i).Countable) :
#print axioms countable_iUnion
    (⋃ i, t i).Countable := by
  have := fun i ↦ (ht i).to_subtype
  rw [iUnion_eq_range_psigma]
  apply countable_range

@[simp]
theorem countable_iUnion_iff [Countable ι] {t : ι → Set α} :
#print axioms countable_iUnion_iff
    (⋃ i, t i).Countable ↔ ∀ i, (t i).Countable :=
  ⟨fun h _ => h.mono <| subset_iUnion _ _, countable_iUnion⟩

theorem Countable.biUnion_iff {s : Set α} {t : ∀ a ∈ s, Set β} (hs : s.Countable) :
#print axioms Countable.biUnion_iff
    (⋃ a ∈ s, t a ‹_›).Countable ↔ ∀ a (ha : a ∈ s), (t a ha).Countable := by
  have := hs.to_subtype
  rw [biUnion_eq_iUnion, countable_iUnion_iff, SetCoe.forall']

theorem Countable.sUnion_iff {s : Set (Set α)} (hs : s.Countable) :
#print axioms Countable.sUnion_iff
    (⋃₀ s).Countable ↔ ∀ a ∈ s, a.Countable := by rw [sUnion_eq_biUnion, hs.biUnion_iff]

alias ⟨_, Countable.biUnion⟩ := Countable.biUnion_iff

alias ⟨_, Countable.sUnion⟩ := Countable.sUnion_iff

@[simp]
theorem countable_union {s t : Set α} : (s ∪ t).Countable ↔ s.Countable ∧ t.Countable := by
#print axioms countable_union
  simp [union_eq_iUnion, and_comm]

theorem Countable.union {s t : Set α} (hs : s.Countable) (ht : t.Countable) : (s ∪ t).Countable :=
#print axioms Countable.union
  countable_union.2 ⟨hs, ht⟩

theorem Countable.of_diff {s t : Set α} (h : (s \ t).Countable) (ht : t.Countable) : s.Countable :=
#print axioms Countable.of_diff
  (h.union ht).mono (subset_diff_union _ _)

@[simp]
theorem countable_insert {s : Set α} {a : α} : (insert a s).Countable ↔ s.Countable := by
#print axioms countable_insert
  simp only [insert_eq, countable_union, countable_singleton, true_and]

protected theorem Countable.insert {s : Set α} (a : α) (h : s.Countable) : (insert a s).Countable :=
#print axioms Countable.insert
  countable_insert.2 h

theorem Finite.countable {s : Set α} (hs : s.Finite) : s.Countable :=
#print axioms Finite.countable
  have := hs.to_subtype; s.to_countable

@[nontriviality]
theorem Countable.of_subsingleton [Subsingleton α] (s : Set α) : s.Countable :=
#print axioms Countable.of_subsingleton
  (Finite.of_subsingleton s).countable

theorem Subsingleton.countable {s : Set α} (hs : s.Subsingleton) : s.Countable :=
#print axioms Subsingleton.countable
  hs.finite.countable

theorem countable_isTop (α : Type*) [PartialOrder α] : { x : α | IsTop x }.Countable :=
#print axioms countable_isTop
  (finite_isTop α).countable

theorem countable_isBot (α : Type*) [PartialOrder α] : { x : α | IsBot x }.Countable :=
#print axioms countable_isBot
  (finite_isBot α).countable

/-- The set of finite subsets of a countable set is countable. -/
theorem countable_setOf_finite_subset {s : Set α} (hs : s.Countable) :
#print axioms countable_setOf_finite_subset
    { t | Set.Finite t ∧ t ⊆ s }.Countable := by
  have := hs.to_subtype
  refine (countable_range fun t : Finset s => Subtype.val '' (t : Set s)).mono ?_
  rintro t ⟨ht, hts⟩
  lift t to Set s using hts
  lift t to Finset s using ht.of_finite_image Subtype.val_injective.injOn
  exact mem_range_self _

/-- The set of finite sets in a countable type is countable. -/
theorem Countable.setOf_finite [Countable α] : {s : Set α | s.Finite}.Countable := by
#print axioms Countable.setOf_finite
  simpa using countable_setOf_finite_subset countable_univ

/-- If the codomain of a map is countable and the fibres are countable, the domain
is countable. -/
theorem Countable.of_preimage_singleton {f : α → β} [Countable β]
#print axioms Countable.of_preimage_singleton
    (h : ∀ (b : β), (f ⁻¹' {b}).Countable) : Countable α := by
  simp_rw [← Set.countable_univ_iff, ← Set.preimage_univ (f := f), ← Set.iUnion_of_singleton,
    Set.preimage_iUnion, Set.countable_iUnion h]

theorem countable_univ_pi {π : α → Type*} [Finite α] {s : ∀ a, Set (π a)}
#print axioms countable_univ_pi
    (hs : ∀ a, (s a).Countable) : (pi univ s).Countable :=
  have := fun a ↦ (hs a).to_subtype; .of_equiv _ (Equiv.Set.univPi s).symm

theorem countable_pi {π : α → Type*} [Finite α] {s : ∀ a, Set (π a)} (hs : ∀ a, (s a).Countable) :
#print axioms countable_pi
    { f : ∀ a, π a | ∀ a, f a ∈ s a }.Countable := by
  simpa only [← mem_univ_pi] using countable_univ_pi hs

protected theorem Countable.prod {s : Set α} {t : Set β} (hs : s.Countable) (ht : t.Countable) :
#print axioms Countable.prod
    Set.Countable (s ×ˢ t) :=
  have := hs.to_subtype; have := ht.to_subtype; .of_equiv _ <| (Equiv.Set.prod _ _).symm

theorem Countable.image2 {s : Set α} {t : Set β} (hs : s.Countable) (ht : t.Countable)
#print axioms Countable.image2
    (f : α → β → γ) : (image2 f s t).Countable := by
  rw [← image_prod]
  exact (hs.prod ht).image _

/-- If a family of disjoint sets is included in a countable set, then only countably many of
them are nonempty. -/
theorem countable_setOf_nonempty_of_disjoint {f : β → Set α}
#print axioms countable_setOf_nonempty_of_disjoint
    (hf : Pairwise (Disjoint on f)) {s : Set α} (h'f : ∀ t, f t ⊆ s) (hs : s.Countable) :
    Set.Countable {t | (f t).Nonempty} := by
  rw [← Set.countable_coe_iff] at hs ⊢
  have : ∀ t : {t // (f t).Nonempty}, ∃ x : s, x.1 ∈ f t := by
    rintro ⟨t, ⟨x, hx⟩⟩
    exact ⟨⟨x, (h'f t hx)⟩, hx⟩
  choose F hF using this
  have A : Injective F := by
    rintro ⟨t, ht⟩ ⟨t', ht'⟩ htt'
    have A : (f t ∩ f t').Nonempty := by
      refine ⟨F ⟨t, ht⟩, hF ⟨t, _⟩, ?_⟩
      rw [htt']
      exact hF ⟨t', _⟩
    simp only [Subtype.mk.injEq]
    by_contra H
    exact not_disjoint_iff_nonempty_inter.2 A (hf H)
  exact Injective.countable A

end Set

theorem Finset.countable_toSet (s : Finset α) : Set.Countable (↑s : Set α) :=
#print axioms Finset.countable_toSet
  s.finite_toSet.countable

#print axioms Countable
#print axioms countable_coe_iff
#print axioms to_countable
#print axioms countable_iff_exists_injective
#print axioms countable_iff_exists_injOn
#print axioms countable_iff_nonempty_encodable
#print axioms Countable.toEncodable
#print axioms enumerateCountable
#print axioms subset_range_enumerate
#print axioms range_enumerateCountable_subset
#print axioms range_enumerateCountable_of_mem
#print axioms enumerateCountable_mem
#print axioms Countable.mono
#print axioms countable_range
#print axioms countable_iff_exists_subset_range
#print axioms countable_iff_exists_surjective
#print axioms countable_univ_iff
#print axioms countable_univ
#print axioms not_countable_univ_iff
#print axioms not_countable_univ
#print axioms Countable.exists_eq_range
#print axioms Countable.image
#print axioms MapsTo.countable_of_injOn
#print axioms Countable.preimage_of_injOn
#print axioms Countable.preimage
#print axioms exists_seq_iSup_eq_top_iff_countable
#print axioms exists_seq_cover_iff_countable
#print axioms countable_of_injective_of_countable_image
#print axioms countable_iUnion
#print axioms countable_iUnion_iff
#print axioms Countable.biUnion_iff
#print axioms Countable.sUnion_iff
#print axioms countable_union
#print axioms Countable.union
#print axioms Countable.of_diff
#print axioms countable_insert
#print axioms Countable.insert
#print axioms Finite.countable
#print axioms Countable.of_subsingleton
#print axioms Subsingleton.countable
#print axioms countable_isTop
#print axioms countable_isBot
#print axioms countable_setOf_finite_subset
#print axioms Countable.setOf_finite
#print axioms Countable.of_preimage_singleton
#print axioms countable_univ_pi
#print axioms countable_pi
#print axioms Countable.prod
#print axioms Countable.image2
#print axioms countable_setOf_nonempty_of_disjoint
#print axioms Finset.countable_toSet

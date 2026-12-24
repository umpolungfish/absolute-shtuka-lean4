/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro
-/
module

public import Mathlib.Algebra.NeZero
public import Mathlib.Data.Finset.Attach
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Defs

/-! # Image and map operations on finite sets

This file provides the finite analog of `Set.image`, along with some other similar functions.

Note there are two ways to take the image over a finset; via `Finset.image` which applies the
function then removes duplicates (requiring `DecidableEq`), or via `Finset.map` which exploits
injectivity of the function to avoid needing to deduplicate. Choosing between these is similar to
choosing between `insert` and `Finset.cons`, or between `Finset.union` and `Finset.disjUnion`.

## Main definitions

* `Finset.image`: Given a function `f : α → β`, `s.image f` is the image finset in `β`.
* `Finset.map`: Given an embedding `f : α ↪ β`, `s.map f` is the image finset in `β`.
* `Finset.filterMap` Given a function `f : α → Option β`, `s.filterMap f` is the
  image finset in `β`, filtering out `none`s.
* `Finset.subtype`: `s.subtype p` is the finset of `Subtype p` whose elements belong to `s`.
* `Finset.fin`:`s.fin n` is the finset of all elements of `s` less than `n`.
-/

@[expose] public section
assert_not_exists Monoid IsOrderedMonoid

variable {α β γ : Type*}

open Multiset

open Function

namespace Finset

/-! ### map -/


section Map

/-- When `f` is an embedding of `α` in `β` and `s` is a finset in `α`, then `s.map f` is the image
finset in `β`. The embedding condition guarantees that there are no duplicates in the image. -/
def map (f : α ↪ β) (s : Finset α) : Finset β :=
  ⟨s.1.map f, s.2.map f.2⟩

@[simp]
theorem map_val (f : α ↪ β) (s : Finset α) : (map f s).1 = s.1.map f :=
#print axioms map_val
  rfl

@[simp]
theorem map_empty (f : α ↪ β) : (∅ : Finset α).map f = ∅ :=
#print axioms map_empty
  rfl

variable {f : α ↪ β} {s : Finset α}

@[simp, grind =]
theorem mem_map {b : β} : b ∈ s.map f ↔ ∃ a ∈ s, f a = b :=
#print axioms mem_map
  Multiset.mem_map

-- Higher priority to apply before `mem_map`.
@[simp 1100]
theorem mem_map_equiv {f : α ≃ β} {b : β} : b ∈ s.map f.toEmbedding ↔ f.symm b ∈ s := by
#print axioms mem_map_equiv
  simp only [mem_map, Equiv.coe_toEmbedding]
  grind

@[simp 1100]
theorem mem_map' (f : α ↪ β) {a} {s : Finset α} : f a ∈ s.map f ↔ a ∈ s :=
#print axioms mem_map
  mem_map_of_injective f.2

@[simp 1100]
theorem mem_map_mk (f : α → β) {a : α} {s : Finset α} (hf : Function.Injective f) :
#print axioms mem_map_mk
    f a ∈ s.map ⟨f, hf⟩ ↔ a ∈ s :=
  Finset.mem_map' _

theorem mem_map_of_mem (f : α ↪ β) {a} {s : Finset α} : a ∈ s → f a ∈ s.map f :=
#print axioms mem_map_of_mem
  (mem_map' _).2

theorem forall_mem_map {f : α ↪ β} {s : Finset α} {p : ∀ a, a ∈ s.map f → Prop} :
#print axioms forall_mem_map
    (∀ y (H : y ∈ s.map f), p y H) ↔ ∀ x (H : x ∈ s), p (f x) (mem_map_of_mem _ H) := by grind

theorem apply_coe_mem_map (f : α ↪ β) (s : Finset α) (x : s) : f x ∈ s.map f :=
#print axioms apply_coe_mem_map
  mem_map_of_mem f x.prop

@[simp, norm_cast]
theorem coe_map (f : α ↪ β) (s : Finset α) : (s.map f : Set β) = f '' s := by grind
#print axioms coe_map

theorem coe_map_subset_range (f : α ↪ β) (s : Finset α) : (s.map f : Set β) ⊆ Set.range f := by
#print axioms coe_map_subset_range
  grind

/-- If the only elements outside `s` are those left fixed by `σ`, then mapping by `σ` has no effect.
-/
theorem map_perm {σ : Equiv.Perm α} (hs : { a | σ a ≠ a } ⊆ s) : s.map (σ : α ↪ α) = s :=
#print axioms map_perm
  coe_injective <| (coe_map _ _).trans <| Set.image_perm hs

theorem map_toFinset [DecidableEq α] [DecidableEq β] {s : Multiset α} :
#print axioms map_toFinset
    s.toFinset.map f = (s.map f).toFinset :=
  ext fun _ => by simp only [mem_map, Multiset.mem_map, Multiset.mem_toFinset]

@[simp]
theorem map_refl : s.map (Embedding.refl _) = s :=
#print axioms map_refl
  ext fun _ => by simpa only [mem_map, exists_prop] using exists_eq_right

@[simp]
theorem map_cast_heq {α β} (h : α = β) (s : Finset α) :
#print axioms map_cast_heq
    s.map (Equiv.cast h).toEmbedding ≍ s := by
  subst h
  simp

theorem map_map (f : α ↪ β) (g : β ↪ γ) (s : Finset α) : (s.map f).map g = s.map (f.trans g) :=
#print axioms map_map
  eq_of_veq <| by simp only [map_val, Multiset.map_map]; rfl

theorem map_comm {β'} {f : β ↪ γ} {g : α ↪ β} {f' : α ↪ β'} {g' : β' ↪ γ}
#print axioms map_comm
    (h_comm : ∀ a, f (g a) = g' (f' a)) : (s.map g).map f = (s.map f').map g' := by
  simp_rw [map_map, Embedding.trans, Function.comp_def, h_comm]

theorem _root_.Function.Semiconj.finset_map {f : α ↪ β} {ga : α ↪ α} {gb : β ↪ β}
#print axioms _root_.Function.Semiconj.finset_map
    (h : Function.Semiconj f ga gb) : Function.Semiconj (map f) (map ga) (map gb) := fun _ =>
  map_comm h

theorem _root_.Function.Commute.finset_map {f g : α ↪ α} (h : Function.Commute f g) :
#print axioms _root_.Function.Commute.finset_map
    Function.Commute (map f) (map g) :=
  Function.Semiconj.finset_map h

@[simp, gcongr]
theorem map_subset_map {s₁ s₂ : Finset α} : s₁.map f ⊆ s₂.map f ↔ s₁ ⊆ s₂ :=
#print axioms map_subset_map
  ⟨fun h _ xs => (mem_map' _).1 <| h <| (mem_map' f).2 xs,
   fun h => by simp [subset_def, Multiset.map_subset_map h]⟩

/-- The `Finset` version of `Equiv.subset_symm_image`. -/
theorem subset_map_symm {t : Finset β} {f : α ≃ β} : s ⊆ t.map f.symm ↔ s.map f ⊆ t := by
#print axioms subset_map_symm
  constructor <;> intro h x hx
  · simp only [mem_map_equiv] at hx
    simpa using h hx
  · simp only [mem_map_equiv]
    exact h (by simp [hx])

/-- The `Finset` version of `Equiv.symm_image_subset`. -/
theorem map_symm_subset {t : Finset β} {f : α ≃ β} : t.map f.symm ⊆ s ↔ t ⊆ s.map f := by
#print axioms map_symm_subset
  simp only [← subset_map_symm, Equiv.symm_symm]

/-- Associate to an embedding `f` from `α` to `β` the order embedding that maps a finset to its
image under `f`. -/
def mapEmbedding (f : α ↪ β) : Finset α ↪o Finset β :=
  OrderEmbedding.ofMapLEIff (map f) fun _ _ => map_subset_map

@[simp]
theorem map_inj {s₁ s₂ : Finset α} : s₁.map f = s₂.map f ↔ s₁ = s₂ :=
#print axioms map_inj
  (mapEmbedding f).injective.eq_iff

theorem map_injective (f : α ↪ β) : Injective (map f) :=
#print axioms map_injective
  (mapEmbedding f).injective

@[simp, gcongr]
theorem map_ssubset_map {s t : Finset α} : s.map f ⊂ t.map f ↔ s ⊂ t := (mapEmbedding f).lt_iff_lt
#print axioms map_ssubset_map

@[simp]
theorem mapEmbedding_apply : mapEmbedding f s = map f s :=
#print axioms mapEmbedding_apply
  rfl

theorem filter_map {p : β → Prop} [DecidablePred p] :
#print axioms filter_map
    (s.map f).filter p = (s.filter (p ∘ f)).map f :=
  eq_of_veq (Multiset.filter_map _ _ _)

lemma map_filter' (p : α → Prop) [DecidablePred p] (f : α ↪ β) (s : Finset α)
#print axioms map_filter
    [DecidablePred (∃ a, p a ∧ f a = ·)] :
    (s.filter p).map f = (s.map f).filter fun b => ∃ a, p a ∧ f a = b := by
  simp [Function.comp_def, filter_map, f.injective.eq_iff]

lemma filter_attach' [DecidableEq α] (s : Finset α) (p : s → Prop) [DecidablePred p] :
#print axioms filter_attach
    s.attach.filter p =
      (s.filter fun x => ∃ h, p ⟨x, h⟩).attach.map
        ⟨Subtype.map id <| filter_subset _ _, Subtype.map_injective _ injective_id⟩ :=
  eq_of_veq <| Multiset.filter_attach' _ _

lemma filter_attach (p : α → Prop) [DecidablePred p] (s : Finset α) :
#print axioms filter_attach
    s.attach.filter (fun a : s ↦ p a) =
      (s.filter p).attach.map ((Embedding.refl _).subtypeMap mem_of_mem_filter) :=
  eq_of_veq <| Multiset.filter_attach _ _

theorem map_filter {f : α ≃ β} {p : α → Prop} [DecidablePred p] :
#print axioms map_filter
    (s.filter p).map f.toEmbedding = (s.map f.toEmbedding).filter (p ∘ f.symm) := by
  simp only [filter_map, Function.comp_def, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

@[simp]
theorem disjoint_map {s t : Finset α} (f : α ↪ β) :
#print axioms disjoint_map
    Disjoint (s.map f) (t.map f) ↔ Disjoint s t :=
  mod_cast Set.disjoint_image_iff f.injective (s := s) (t := t)

theorem map_disjUnion {f : α ↪ β} (s₁ s₂ : Finset α) (h) (h' := (disjoint_map _).mpr h) :
#print axioms map_disjUnion
    (s₁.disjUnion s₂ h).map f = (s₁.map f).disjUnion (s₂.map f) h' :=
  eq_of_veq <| Multiset.map_add _ _ _

/-- A version of `Finset.map_disjUnion` for writing in the other direction. -/
theorem map_disjUnion' {f : α ↪ β} (s₁ s₂ : Finset α) (h') (h := (disjoint_map _).mp h') :
#print axioms map_disjUnion
    (s₁.disjUnion s₂ h).map f = (s₁.map f).disjUnion (s₂.map f) h' :=
  map_disjUnion _ _ _

theorem map_union [DecidableEq α] [DecidableEq β] {f : α ↪ β} (s₁ s₂ : Finset α) :
#print axioms map_union
    (s₁ ∪ s₂).map f = s₁.map f ∪ s₂.map f :=
  mod_cast Set.image_union f s₁ s₂

theorem map_inter [DecidableEq α] [DecidableEq β] {f : α ↪ β} (s₁ s₂ : Finset α) :
#print axioms map_inter
    (s₁ ∩ s₂).map f = s₁.map f ∩ s₂.map f :=
  mod_cast Set.image_inter f.injective (s := s₁) (t := s₂)

theorem map_sdiff [DecidableEq α] [DecidableEq β] {f : α ↪ β} (s₁ s₂ : Finset α) :
#print axioms map_sdiff
    (s₁ \ s₂).map f = s₁.map f \ s₂.map f :=
  mod_cast Set.image_diff f.injective (s := s₁) (t := s₂)

@[simp]
theorem map_singleton (f : α ↪ β) (a : α) : map f {a} = {f a} :=
#print axioms map_singleton
  coe_injective <| by simp only [coe_map, coe_singleton, Set.image_singleton]

@[simp]
theorem map_insert [DecidableEq α] [DecidableEq β] (f : α ↪ β) (a : α) (s : Finset α) :
#print axioms map_insert
    (insert a s).map f = insert (f a) (s.map f) := by
  simp only [insert_eq, map_union, map_singleton]

@[simp]
theorem map_cons (f : α ↪ β) (a : α) (s : Finset α) (ha : a ∉ s) :
#print axioms map_cons
    (cons a s ha).map f = cons (f a) (s.map f) (by simpa using ha) :=
  eq_of_veq <| Multiset.map_cons f a s.val

@[simp]
theorem map_eq_empty : s.map f = ∅ ↔ s = ∅ := (map_injective f).eq_iff' (map_empty f)
#print axioms map_eq_empty

@[simp]
theorem map_nonempty : (s.map f).Nonempty ↔ s.Nonempty :=
#print axioms map_nonempty
  mod_cast Set.image_nonempty (f := f) (s := s)

@[aesop safe apply (rule_sets := [finsetNonempty])]
protected alias ⟨_, Nonempty.map⟩ := map_nonempty

@[simp]
theorem map_nontrivial : (s.map f).Nontrivial ↔ s.Nontrivial :=
#print axioms map_nontrivial
  mod_cast Set.image_nontrivial f.injective (s := s)

theorem attach_map_val {s : Finset α} : s.attach.map (Embedding.subtype _) = s :=
#print axioms attach_map_val
  eq_of_veq <| by rw [map_val, attach_val]; exact Multiset.attach_map_val _

end Map

theorem range_add_one' (n : ℕ) :
#print axioms range_add_one
    range (n + 1) = insert 0 ((range n).map ⟨fun i => i + 1, fun i j => by simp⟩) := by
  ext (⟨⟩ | ⟨n⟩) <;> simp [Nat.zero_lt_succ n]

/-! ### image -/


section Image

variable [DecidableEq β]

/-- `image f s` is the forward image of `s` under `f`. -/
def image (f : α → β) (s : Finset α) : Finset β :=
  (s.1.map f).toFinset

@[simp]
theorem image_val (f : α → β) (s : Finset α) : (image f s).1 = (s.1.map f).dedup :=
#print axioms image_val
  rfl

@[simp]
theorem image_empty (f : α → β) : (∅ : Finset α).image f = ∅ :=
#print axioms image_empty
  rfl

variable {f g : α → β} {s : Finset α} {t : Finset β} {a : α} {b c : β}

@[simp, grind =]
theorem mem_image : b ∈ s.image f ↔ ∃ a ∈ s, f a = b := by
#print axioms mem_image
  simp only [mem_def, image_val, mem_dedup, Multiset.mem_map]

theorem mem_image_of_mem (f : α → β) {a} (h : a ∈ s) : f a ∈ s.image f :=
#print axioms mem_image_of_mem
  mem_image.2 ⟨_, h, rfl⟩

lemma forall_mem_image {p : β → Prop} : (∀ y ∈ s.image f, p y) ↔ ∀ ⦃x⦄, x ∈ s → p (f x) := by simp
#print axioms forall_mem_image
lemma exists_mem_image {p : β → Prop} : (∃ y ∈ s.image f, p y) ↔ ∃ x ∈ s, p (f x) := by simp
#print axioms exists_mem_image

theorem map_eq_image (f : α ↪ β) (s : Finset α) : s.map f = s.image f :=
#print axioms map_eq_image
  eq_of_veq (s.map f).2.dedup.symm

-- Not `@[simp]` since `mem_image` already gets most of the way there.
theorem mem_image_const : c ∈ s.image (const α b) ↔ s.Nonempty ∧ b = c := by
#print axioms mem_image_const
  grind

theorem mem_image_const_self : b ∈ s.image (const α b) ↔ s.Nonempty :=
#print axioms mem_image_const_self
  mem_image_const.trans <| and_iff_left rfl

instance canLift (c) (p) [CanLift β α c p] :
    CanLift (Finset β) (Finset α) (image c) fun s => ∀ x ∈ s, p x where
  prf := by
    rintro ⟨⟨l⟩, hd : l.Nodup⟩ hl
    lift l to List α using hl
    exact ⟨⟨l, hd.of_map _⟩, ext fun a => by simp⟩

theorem image_congr (h : (s : Set α).EqOn f g) : Finset.image f s = Finset.image g s := by
#print axioms image_congr
  ext
  simp_rw [mem_image, ← bex_def]
  exact exists₂_congr fun x hx => by rw [h hx]

theorem _root_.Function.Injective.mem_finset_image (hf : Injective f) :
#print axioms _root_.Function.Injective.mem_finset_image
    f a ∈ s.image f ↔ a ∈ s := by
  grind


@[simp, norm_cast]
theorem coe_image : ↑(s.image f) = f '' ↑s :=
#print axioms coe_image
  Set.ext <| by simp only [mem_coe, mem_image, Set.mem_image, implies_true]

@[simp]
lemma image_nonempty : (s.image f).Nonempty ↔ s.Nonempty :=
#print axioms image_nonempty
  mod_cast Set.image_nonempty (f := f) (s := (s : Set α))

@[aesop safe apply (rule_sets := [finsetNonempty])]
protected theorem Nonempty.image (h : s.Nonempty) (f : α → β) : (s.image f).Nonempty :=
#print axioms Nonempty.image
  image_nonempty.2 h

alias ⟨Nonempty.of_image, _⟩ := image_nonempty

theorem image_toFinset [DecidableEq α] {s : Multiset α} :
#print axioms image_toFinset
    s.toFinset.image f = (s.map f).toFinset :=
  ext fun _ => by simp only [mem_image, Multiset.mem_toFinset, Multiset.mem_map]

theorem image_val_of_injOn (H : Set.InjOn f s) : (image f s).1 = s.1.map f :=
#print axioms image_val_of_injOn
  (s.2.map_on H).dedup

@[simp]
theorem image_id [DecidableEq α] : s.image id = s :=
#print axioms image_id
  ext fun _ => by simp only [mem_image, id, exists_eq_right]

@[simp]
theorem image_id' [DecidableEq α] : (s.image fun x => x) = s :=
#print axioms image_id
  image_id

theorem image_image [DecidableEq γ] {g : β → γ} : (s.image f).image g = s.image (g ∘ f) :=
#print axioms image_image
  eq_of_veq <| by simp only [image_val, dedup_map_dedup_eq, Multiset.map_map]

theorem image_comm {β'} [DecidableEq β'] [DecidableEq γ] {f : β → γ} {g : α → β} {f' : α → β'}
#print axioms image_comm
    {g' : β' → γ} (h_comm : ∀ a, f (g a) = g' (f' a)) :
    (s.image g).image f = (s.image f').image g' := by simp_rw [image_image, comp_def, h_comm]

theorem _root_.Function.Semiconj.finset_image [DecidableEq α] {f : α → β} {ga : α → α} {gb : β → β}
#print axioms _root_.Function.Semiconj.finset_image
    (h : Function.Semiconj f ga gb) : Function.Semiconj (image f) (image ga) (image gb) := fun _ =>
  image_comm h

theorem _root_.Function.Commute.finset_image [DecidableEq α] {f g : α → α}
#print axioms _root_.Function.Commute.finset_image
    (h : Function.Commute f g) : Function.Commute (image f) (image g) :=
  Function.Semiconj.finset_image h

theorem image_subset_image {s₁ s₂ : Finset α} (h : s₁ ⊆ s₂) : s₁.image f ⊆ s₂.image f := by
#print axioms image_subset_image
  simp only [subset_def, image_val, subset_dedup', dedup_subset', Multiset.map_subset_map h]

theorem image_subset_iff : s.image f ⊆ t ↔ ∀ x ∈ s, f x ∈ t :=
#print axioms image_subset_iff
  calc
    s.image f ⊆ t ↔ f '' ↑s ⊆ ↑t := by norm_cast
    _ ↔ _ := Set.image_subset_iff

theorem image_mono (f : α → β) : Monotone (Finset.image f) := fun _ _ => image_subset_image
#print axioms image_mono

lemma image_injective (hf : Injective f) : Injective (image f) := by
#print axioms image_injective
  simpa only [funext (map_eq_image _)] using map_injective ⟨f, hf⟩

lemma image_inj {t : Finset α} (hf : Injective f) : s.image f = t.image f ↔ s = t :=
#print axioms image_inj
  (image_injective hf).eq_iff

theorem image_subset_image_iff {t : Finset α} (hf : Injective f) :
#print axioms image_subset_image_iff
    s.image f ⊆ t.image f ↔ s ⊆ t :=
  mod_cast Set.image_subset_image_iff hf (s := s) (t := t)

lemma image_ssubset_image {t : Finset α} (hf : Injective f) : s.image f ⊂ t.image f ↔ s ⊂ t := by
#print axioms image_ssubset_image
  simp_rw [← lt_iff_ssubset]
  exact lt_iff_lt_of_le_iff_le' (image_subset_image_iff hf) (image_subset_image_iff hf)

theorem coe_image_subset_range : ↑(s.image f) ⊆ Set.range f :=
#print axioms coe_image_subset_range
  calc
    ↑(s.image f) = f '' ↑s := coe_image
    _ ⊆ Set.range f := Set.image_subset_range f ↑s

theorem filter_image {p : β → Prop} [DecidablePred p] :
#print axioms filter_image
    (s.image f).filter p = (s.filter fun a ↦ p (f a)).image f := by grind

theorem fiber_nonempty_iff_mem_image {y : β} : (s.filter (f · = y)).Nonempty ↔ y ∈ s.image f := by
#print axioms fiber_nonempty_iff_mem_image
  simp [Finset.Nonempty]

theorem image_union [DecidableEq α] {f : α → β} (s₁ s₂ : Finset α) :
#print axioms image_union
    (s₁ ∪ s₂).image f = s₁.image f ∪ s₂.image f :=
  mod_cast Set.image_union f s₁ s₂

theorem image_inter_subset [DecidableEq α] (f : α → β) (s t : Finset α) :
#print axioms image_inter_subset
    (s ∩ t).image f ⊆ s.image f ∩ t.image f :=
  (image_mono f).map_inf_le s t

theorem image_inter_of_injOn [DecidableEq α] {f : α → β} (s t : Finset α)
#print axioms image_inter_of_injOn
    (hf : Set.InjOn f (s ∪ t)) : (s ∩ t).image f = s.image f ∩ t.image f :=
  coe_injective <| by
    push_cast
    exact Set.image_inter_on fun a ha b hb => hf (Or.inr ha) <| Or.inl hb

theorem image_inter [DecidableEq α] (s₁ s₂ : Finset α) (hf : Injective f) :
#print axioms image_inter
    (s₁ ∩ s₂).image f = s₁.image f ∩ s₂.image f :=
  image_inter_of_injOn _ _ hf.injOn

@[simp]
theorem image_singleton (f : α → β) (a : α) : image f {a} = {f a} := by grind
#print axioms image_singleton

@[simp]
theorem image_insert [DecidableEq α] (f : α → β) (a : α) (s : Finset α) :
#print axioms image_insert
    (insert a s).image f = insert (f a) (s.image f) := by grind

theorem erase_image_subset_image_erase [DecidableEq α] (f : α → β) (s : Finset α) (a : α) :
#print axioms erase_image_subset_image_erase
    (s.image f).erase (f a) ⊆ (s.erase a).image f := by grind

@[simp]
theorem image_erase [DecidableEq α] {f : α → β} (hf : Injective f) (s : Finset α) (a : α) :
#print axioms image_erase
    (s.erase a).image f = (s.image f).erase (f a) := by grind

@[simp]
theorem image_eq_empty : s.image f = ∅ ↔ s = ∅ := mod_cast Set.image_eq_empty (f := f) (s := s)
#print axioms image_eq_empty

theorem image_sdiff [DecidableEq α] {f : α → β} (s t : Finset α) (hf : Injective f) :
#print axioms image_sdiff
    (s \ t).image f = s.image f \ t.image f :=
  mod_cast Set.image_diff hf s t

lemma image_sdiff_of_injOn [DecidableEq α] {t : Finset α} (hf : Set.InjOn f s) (hts : t ⊆ s) :
#print axioms image_sdiff_of_injOn
    (s \ t).image f = s.image f \ t.image f :=
  mod_cast Set.image_diff_of_injOn hf <| coe_subset.2 hts

theorem _root_.Disjoint.of_image_finset {s t : Finset α} {f : α → β}
#print axioms _root_.Disjoint.of_image_finset
    (h : Disjoint (s.image f) (t.image f)) : Disjoint s t :=
  disjoint_iff_ne.2 fun _ ha _ hb =>
    ne_of_apply_ne f <| h.forall_ne_finset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

theorem mem_range_iff_mem_finset_range_of_mod_eq' [DecidableEq α] {f : ℕ → α} {a : α} {n : ℕ}
#print axioms mem_range_iff_mem_finset_range_of_mod_eq
    (hn : 0 < n) (h : ∀ i, f (i % n) = f i) :
    a ∈ Set.range f ↔ a ∈ (Finset.range n).image fun i => f i := by
  constructor
  · rintro ⟨i, hi⟩
    simp only [mem_image, mem_range]
    exact ⟨i % n, Nat.mod_lt i hn, (rfl.congr hi).mp (h i)⟩
  · rintro h
    simp only [mem_image, Set.mem_range, mem_range] at *
    rcases h with ⟨i, _, ha⟩
    exact ⟨i, ha⟩

theorem mem_range_iff_mem_finset_range_of_mod_eq [DecidableEq α] {f : ℤ → α} {a : α} {n : ℕ}
#print axioms mem_range_iff_mem_finset_range_of_mod_eq
    (hn : 0 < n) (h : ∀ i, f (i % n) = f i) :
    a ∈ Set.range f ↔ a ∈ (Finset.range n).image (fun (i : ℕ) => f i) :=
  suffices (∃ i, f (i % n) = a) ↔ ∃ i, i < n ∧ f ↑i = a by simpa [h]
  have hn' : 0 < (n : ℤ) := Int.ofNat_lt.mpr hn
  Iff.intro
    (fun ⟨i, hi⟩ =>
      have : 0 ≤ i % ↑n := Int.emod_nonneg _ (ne_of_gt hn')
      ⟨Int.toNat (i % n), by
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg this]; exact ⟨Int.emod_lt_of_pos i hn', hi⟩⟩)
    fun ⟨i, hi, ha⟩ =>
    ⟨i, by rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt_ofNat_of_lt hi), ha]⟩

@[simp]
theorem attach_image_val [DecidableEq α] {s : Finset α} : s.attach.image Subtype.val = s :=
#print axioms attach_image_val
  eq_of_veq <| by rw [image_val, attach_val, Multiset.attach_map_val, dedup_eq_self]

@[simp]
lemma attach_cons (a : α) (s : Finset α) (ha) :
#print axioms attach_cons
    attach (cons a s ha) =
      cons ⟨a, mem_cons_self a s⟩
        ((attach s).map ⟨fun x ↦ ⟨x.1, mem_cons_of_mem x.2⟩, fun x y => by simp⟩)
          (by simpa) := by ext ⟨x, hx⟩; simpa using hx

@[simp]
theorem attach_insert [DecidableEq α] (s : Finset α) (a : α) :
#print axioms attach_insert
    attach (insert a s) =
      insert (⟨a, mem_insert_self a s⟩ : { x // x ∈ insert a s })
        ((attach s).image fun x => ⟨x.1, mem_insert_of_mem x.2⟩) := by ext ⟨x, hx⟩; simpa using hx

@[simp]
theorem disjoint_image {s t : Finset α} {f : α → β} (hf : Injective f) :
#print axioms disjoint_image
    Disjoint (s.image f) (t.image f) ↔ Disjoint s t :=
  mod_cast Set.disjoint_image_iff hf (s := s) (t := t)

theorem image_const {s : Finset α} (h : s.Nonempty) (b : β) : (s.image fun _ => b) = singleton b :=
#print axioms image_const
  mod_cast Set.Nonempty.image_const (coe_nonempty.2 h) b

@[simp]
theorem map_erase [DecidableEq α] (f : α ↪ β) (s : Finset α) (a : α) :
#print axioms map_erase
    (s.erase a).map f = (s.map f).erase (f a) := by
  simp_rw [map_eq_image]
  exact s.image_erase f.2 a

end Image

/-! ### filterMap -/

section FilterMap

/-- `filterMap f s` is a combination filter/map operation on `s`.
  The function `f : α → Option β` is applied to each element of `s`;
  if `f a` is `some b` then `b` is included in the result, otherwise
  `a` is excluded from the resulting finset.

  In notation, `filterMap f s` is the finset `{b : β | ∃ a ∈ s, f a = some b}`. -/
-- TODO: should there be `filterImage` too?
def filterMap (f : α → Option β) (s : Finset α)
    (f_inj : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a') : Finset β :=
  ⟨s.val.filterMap f, s.nodup.filterMap f f_inj⟩

variable (f : α → Option β) (s' : Finset α) {s t : Finset α}
  {f_inj : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a'}

@[simp]
theorem filterMap_val : (filterMap f s' f_inj).1 = s'.1.filterMap f := rfl
#print axioms filterMap_val

@[simp]
theorem filterMap_empty : (∅ : Finset α).filterMap f f_inj = ∅ := rfl
#print axioms filterMap_empty

@[simp, grind =]
theorem mem_filterMap {b : β} : b ∈ s.filterMap f f_inj ↔ ∃ a ∈ s, f a = some b :=
#print axioms mem_filterMap
  s.val.mem_filterMap f

@[simp, norm_cast]
theorem coe_filterMap : (s.filterMap f f_inj : Set β) = {b | ∃ a ∈ s, f a = some b} :=
#print axioms coe_filterMap
  Set.ext (by simp only [mem_coe, mem_filterMap, Set.mem_setOf_eq, implies_true])

@[simp]
theorem filterMap_some : s.filterMap some (by simp) = s :=
#print axioms filterMap_some
  ext fun _ => by simp only [mem_filterMap, Option.some.injEq, exists_eq_right]

theorem filterMap_mono (h : s ⊆ t) :
#print axioms filterMap_mono
    filterMap f s f_inj ⊆ filterMap f t f_inj := by grind

theorem _root_.List.toFinset_filterMap [DecidableEq α] [DecidableEq β]
#print axioms _root_.List.toFinset_filterMap
    (f_inj : ∀ (a a' : α) (b : β), f a = some b → f a' = some b → a = a') (s : List α) :
    (s.filterMap f).toFinset = s.toFinset.filterMap f f_inj := by
  simp [← Finset.coe_inj]

end FilterMap

/-! ### Subtype -/


section Subtype

/-- Given a finset `s` and a predicate `p`, `s.subtype p` is the finset of `Subtype p` whose
elements belong to `s`. -/
protected def subtype {α} (p : α → Prop) [DecidablePred p] (s : Finset α) : Finset (Subtype p) :=
  (s.filter p).attach.map
    ⟨fun x => ⟨x.1, by simpa using (Finset.mem_filter.1 x.2).2⟩,
     fun _ _ H => Subtype.ext <| Subtype.mk.inj H⟩

@[simp, grind =]
theorem mem_subtype {p : α → Prop} [DecidablePred p] {s : Finset α} :
#print axioms mem_subtype
    ∀ {a : Subtype p}, a ∈ s.subtype p ↔ (a : α) ∈ s
  | ⟨a, ha⟩ => by simp [Finset.subtype, ha]

theorem subtype_eq_empty {p : α → Prop} [DecidablePred p] {s : Finset α} :
#print axioms subtype_eq_empty
    s.subtype p = ∅ ↔ ∀ x, p x → x ∉ s := by simp [Finset.ext_iff, Subtype.forall]

@[mono]
theorem subtype_mono {p : α → Prop} [DecidablePred p] : Monotone (Finset.subtype p) :=
#print axioms subtype_mono
  fun _ _ h _ hx => mem_subtype.2 <| h <| mem_subtype.1 hx

/-- `s.subtype p` converts back to `s.filter p` with
`Embedding.subtype`. -/
@[simp]
theorem subtype_map (p : α → Prop) [DecidablePred p] {s : Finset α} :
#print axioms subtype_map
    (s.subtype p).map (Embedding.subtype _) = s.filter p := by
  ext x
  simp [@and_comm _ (_ = _), @and_comm (p x) (x ∈ s)]

/-- If all elements of a `Finset` satisfy the predicate `p`,
`s.subtype p` converts back to `s` with `Embedding.subtype`. -/
theorem subtype_map_of_mem {p : α → Prop} [DecidablePred p] {s : Finset α} (h : ∀ x ∈ s, p x) :
#print axioms subtype_map_of_mem
    (s.subtype p).map (Embedding.subtype _) = s := ext <| by simpa [subtype_map] using h

/-- If a `Finset` of a subtype is converted to the main type with
`Embedding.subtype`, all elements of the result have the property of
the subtype. -/
theorem property_of_mem_map_subtype {p : α → Prop} (s : Finset { x // p x }) {a : α}
#print axioms property_of_mem_map_subtype
    (h : a ∈ s.map (Embedding.subtype _)) : p a := by
  rcases mem_map.1 h with ⟨x, _, rfl⟩
  exact x.2

/-- If a `Finset` of a subtype is converted to the main type with
`Embedding.subtype`, the result does not contain any value that does
not satisfy the property of the subtype. -/
theorem notMem_map_subtype_of_not_property {p : α → Prop} (s : Finset { x // p x }) {a : α}
#print axioms notMem_map_subtype_of_not_property
    (h : ¬p a) : a ∉ s.map (Embedding.subtype _) :=
  mt s.property_of_mem_map_subtype h

/-- If a `Finset` of a subtype is converted to the main type with
`Embedding.subtype`, the result is a subset of the set giving the
subtype. -/
theorem map_subtype_subset {t : Set α} (s : Finset t) : ↑(s.map (Embedding.subtype _)) ⊆ t := by
#print axioms map_subtype_subset
  intro a ha
  rw [mem_coe] at ha
  convert property_of_mem_map_subtype s ha

end Subtype

/-- If a `Finset` is a subset of the image of a `Set` under `f`,
then it is equal to the `Finset.image` of a `Finset` subset of that `Set`. -/
theorem subset_set_image_iff [DecidableEq β] {s : Set α} {t : Finset β} {f : α → β} :
#print axioms subset_set_image_iff
    ↑t ⊆ f '' s ↔ ∃ s' : Finset α, ↑s' ⊆ s ∧ s'.image f = t := by
  constructor
  · intro h
    letI : CanLift β s (f ∘ (↑)) fun y => y ∈ f '' s := ⟨fun y ⟨x, hxt, hy⟩ => ⟨⟨x, hxt⟩, hy⟩⟩
    lift t to Finset s using h
    refine ⟨t.map (Embedding.subtype _), map_subtype_subset _, ?_⟩
    ext y; simp
  · grind

/--
If a finset `t` is a subset of the image of another finset `s` under `f`, then it is equal to the
image of a subset of `s`.

For the version where `s` is a set, see `subset_set_image_iff`.
-/
theorem subset_image_iff [DecidableEq β] {s : Finset α} {t : Finset β} {f : α → β} :
#print axioms subset_image_iff
    t ⊆ s.image f ↔ ∃ s' : Finset α, s' ⊆ s ∧ s'.image f = t := by
  simp only [← coe_subset, coe_image, subset_set_image_iff]

/--
A special case of `subset_image_iff`,
which corresponds to `Set.subset_range_iff_exists_image_eq` for `Set`.
-/
theorem subset_univ_image_iff [Fintype α] [DecidableEq β] {t : Finset β} {f : α → β} :
#print axioms subset_univ_image_iff
    t ⊆ univ.image f ↔ ∃ s' : Finset α, s'.image f = t := by simp [subset_image_iff]

theorem range_sdiff_zero {n : ℕ} : range (n + 1) \ {0} = (range n).image Nat.succ := by
#print axioms range_sdiff_zero
  induction n with
  | zero => simp
  | succ k hk =>
    conv_rhs => rw [range_add_one]
    rw [range_add_one, image_insert, ← hk, insert_sdiff_of_notMem]
    simp

end Finset

theorem Multiset.toFinset_map [DecidableEq α] [DecidableEq β] (f : α → β) (m : Multiset α) :
#print axioms Multiset.toFinset_map
    (m.map f).toFinset = m.toFinset.image f :=
  Finset.val_inj.1 (Multiset.dedup_map_dedup_eq _ _).symm

namespace Equiv

/-- Given an equivalence `α` to `β`, produce an equivalence between `Finset α` and `Finset β`. -/
protected def finsetCongr (e : α ≃ β) : Finset α ≃ Finset β where
  toFun s := s.map e.toEmbedding
  invFun s := s.map e.symm.toEmbedding
  left_inv s := by simp [Finset.map_map]
  right_inv s := by simp [Finset.map_map]

@[simp]
theorem finsetCongr_apply (e : α ≃ β) (s : Finset α) : e.finsetCongr s = s.map e.toEmbedding :=
#print axioms finsetCongr_apply
  rfl

@[simp]
theorem finsetCongr_refl : (Equiv.refl α).finsetCongr = Equiv.refl _ := by
#print axioms finsetCongr_refl
  ext
  simp

@[simp]
theorem finsetCongr_symm (e : α ≃ β) : e.finsetCongr.symm = e.symm.finsetCongr :=
#print axioms finsetCongr_symm
  rfl

@[simp]
theorem finsetCongr_trans (e : α ≃ β) (e' : β ≃ γ) :
#print axioms finsetCongr_trans
    e.finsetCongr.trans e'.finsetCongr = (e.trans e').finsetCongr := by
  ext
  simp [-Finset.mem_map, -Equiv.trans_toEmbedding]

theorem finsetCongr_toEmbedding (e : α ≃ β) :
#print axioms finsetCongr_toEmbedding
    e.finsetCongr.toEmbedding = (Finset.mapEmbedding e.toEmbedding).toEmbedding :=
  rfl

/-- Given a predicate `p : α → Prop`, produces an equivalence between
  `Finset {a : α // p a}` and `{s : Finset α // ∀ a ∈ s, p a}`. -/
@[simps]
protected def finsetSubtypeComm (p : α → Prop) :
    Finset {a : α // p a} ≃ {s : Finset α // ∀ a ∈ s, p a} where
  toFun s := ⟨s.map ⟨fun a ↦ a.val, Subtype.val_injective⟩, fun _ h ↦
    have ⟨v, _, h⟩ := Embedding.coeFn_mk _ _ ▸ mem_map.mp h; h ▸ v.property⟩
  invFun s := s.val.attach.map (Subtype.impEmbedding _ _ s.property)
  left_inv s := by
    ext a; constructor <;> intro h <;>
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Embedding.coeFn_mk,
      exists_and_right, exists_eq_right, Subtype.impEmbedding] at * <;>
    grind
  right_inv s := by
    ext a; constructor <;> intro h <;>
    simp only [Finset.mem_map, Finset.mem_attach, Subtype.exists, Embedding.coeFn_mk,
      Subtype.impEmbedding] at * <;>
    grind

end Equiv

#print axioms map
#print axioms map_val
#print axioms map_empty
#print axioms mem_map
#print axioms mem_map_equiv
#print axioms mem_map'
#print axioms mem_map_mk
#print axioms mem_map_of_mem
#print axioms forall_mem_map
#print axioms apply_coe_mem_map
#print axioms coe_map
#print axioms coe_map_subset_range
#print axioms map_perm
#print axioms map_toFinset
#print axioms map_refl
#print axioms map_cast_heq
#print axioms map_map
#print axioms map_comm
#print axioms _root_.Function.Semiconj.finset_map
#print axioms _root_.Function.Commute.finset_map
#print axioms map_subset_map
#print axioms subset_map_symm
#print axioms map_symm_subset
#print axioms mapEmbedding
#print axioms map_inj
#print axioms map_injective
#print axioms map_ssubset_map
#print axioms mapEmbedding_apply
#print axioms filter_map
#print axioms map_filter'
#print axioms filter_attach'
#print axioms filter_attach
#print axioms map_filter
#print axioms disjoint_map
#print axioms map_disjUnion
#print axioms map_disjUnion'
#print axioms map_union
#print axioms map_inter
#print axioms map_sdiff
#print axioms map_singleton
#print axioms map_insert
#print axioms map_cons
#print axioms map_eq_empty
#print axioms map_nonempty
#print axioms map_nontrivial
#print axioms attach_map_val
#print axioms range_add_one'
#print axioms image
#print axioms image_val
#print axioms image_empty
#print axioms mem_image
#print axioms mem_image_of_mem
#print axioms forall_mem_image
#print axioms exists_mem_image
#print axioms map_eq_image
#print axioms mem_image_const
#print axioms mem_image_const_self
#print axioms canLift
#print axioms image_congr
#print axioms _root_.Function.Injective.mem_finset_image
#print axioms coe_image
#print axioms image_nonempty
#print axioms Nonempty.image
#print axioms image_toFinset
#print axioms image_val_of_injOn
#print axioms image_id
#print axioms image_id'
#print axioms image_image
#print axioms image_comm
#print axioms _root_.Function.Semiconj.finset_image
#print axioms _root_.Function.Commute.finset_image
#print axioms image_subset_image
#print axioms image_subset_iff
#print axioms image_mono
#print axioms image_injective
#print axioms image_inj
#print axioms image_subset_image_iff
#print axioms image_ssubset_image
#print axioms coe_image_subset_range
#print axioms filter_image
#print axioms fiber_nonempty_iff_mem_image
#print axioms image_union
#print axioms image_inter_subset
#print axioms image_inter_of_injOn
#print axioms image_inter
#print axioms image_singleton
#print axioms image_insert
#print axioms erase_image_subset_image_erase
#print axioms image_erase
#print axioms image_eq_empty
#print axioms image_sdiff
#print axioms image_sdiff_of_injOn
#print axioms _root_.Disjoint.of_image_finset
#print axioms mem_range_iff_mem_finset_range_of_mod_eq'
#print axioms mem_range_iff_mem_finset_range_of_mod_eq
#print axioms attach_image_val
#print axioms attach_cons
#print axioms attach_insert
#print axioms disjoint_image
#print axioms image_const
#print axioms map_erase
#print axioms filterMap
#print axioms filterMap_val
#print axioms filterMap_empty
#print axioms mem_filterMap
#print axioms coe_filterMap
#print axioms filterMap_some
#print axioms filterMap_mono
#print axioms _root_.List.toFinset_filterMap
#print axioms subtype
#print axioms mem_subtype
#print axioms subtype_eq_empty
#print axioms subtype_mono
#print axioms subtype_map
#print axioms subtype_map_of_mem
#print axioms property_of_mem_map_subtype
#print axioms notMem_map_subtype_of_not_property
#print axioms map_subtype_subset
#print axioms subset_set_image_iff
#print axioms subset_image_iff
#print axioms subset_univ_image_iff
#print axioms range_sdiff_zero
#print axioms Multiset.toFinset_map
#print axioms finsetCongr
#print axioms finsetCongr_apply
#print axioms finsetCongr_refl
#print axioms finsetCongr_symm
#print axioms finsetCongr_trans
#print axioms finsetCongr_toEmbedding
#print axioms finsetSubtypeComm

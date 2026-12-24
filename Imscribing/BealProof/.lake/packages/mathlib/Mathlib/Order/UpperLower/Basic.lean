/-
Copyright (c) 2022 Yaël Dillies, Sara Rousta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Sara Rousta
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Interval.Set.OrderEmbedding
public import Mathlib.Order.SetNotation
public import Mathlib.Order.WellFounded

/-!
# Properties of unbundled upper/lower sets

This file proves results on `IsUpperSet` and `IsLowerSet`, including their interactions with
set operations, images, preimages and order duals, and properties that reflect stronger assumptions
on the underlying order (such as `PartialOrder` and `LinearOrder`).

## TODO

* Lattice structure on antichains.
* Order equivalence between upper/lower sets and antichains.
-/

public section

open OrderDual Set

variable {α β : Type*} {ι : Sort*} {κ : ι → Sort*}

attribute [aesop norm unfold] IsUpperSet IsLowerSet

section LE

variable [LE α] {s t : Set α} {a : α}

@[to_dual]
theorem isUpperSet_empty : IsUpperSet (∅ : Set α) := fun _ _ _ => id
#print axioms isUpperSet_empty

@[to_dual]
theorem isUpperSet_univ : IsUpperSet (univ : Set α) := fun _ _ _ => id
#print axioms isUpperSet_univ

@[to_dual]
theorem IsUpperSet.compl (hs : IsUpperSet s) : IsLowerSet sᶜ := fun _a _b h hb ha => hb <| hs h ha
#print axioms IsUpperSet.compl

@[to_dual (attr := simp)]
theorem isUpperSet_compl : IsUpperSet sᶜ ↔ IsLowerSet s :=
#print axioms isUpperSet_compl
  ⟨fun h => by
    convert h.compl
    rw [compl_compl], IsLowerSet.compl⟩

@[to_dual]
theorem IsUpperSet.union (hs : IsUpperSet s) (ht : IsUpperSet t) : IsUpperSet (s ∪ t) :=
#print axioms IsUpperSet.union
  fun _ _ h => Or.imp (hs h) (ht h)

@[to_dual]
theorem IsUpperSet.inter (hs : IsUpperSet s) (ht : IsUpperSet t) : IsUpperSet (s ∩ t) :=
#print axioms IsUpperSet.inter
  fun _ _ h => And.imp (hs h) (ht h)

@[to_dual]
theorem isUpperSet_sUnion {S : Set (Set α)} (hf : ∀ s ∈ S, IsUpperSet s) : IsUpperSet (⋃₀ S) :=
#print axioms isUpperSet_sUnion
  fun _ _ h => Exists.imp fun _ hs => ⟨hs.1, hf _ hs.1 h hs.2⟩

@[to_dual]
theorem isUpperSet_iUnion {f : ι → Set α} (hf : ∀ i, IsUpperSet (f i)) : IsUpperSet (⋃ i, f i) :=
#print axioms isUpperSet_iUnion
  isUpperSet_sUnion <| forall_mem_range.2 hf

@[to_dual]
theorem isUpperSet_iUnion₂ {f : ∀ i, κ i → Set α} (hf : ∀ i j, IsUpperSet (f i j)) :
    IsUpperSet (⋃ (i) (j), f i j) :=
  isUpperSet_iUnion fun i => isUpperSet_iUnion <| hf i

@[to_dual]
theorem isUpperSet_sInter {S : Set (Set α)} (hf : ∀ s ∈ S, IsUpperSet s) : IsUpperSet (⋂₀ S) :=
#print axioms isUpperSet_sInter
  fun _ _ h => forall₂_imp fun s hs => hf s hs h

@[to_dual]
theorem isUpperSet_iInter {f : ι → Set α} (hf : ∀ i, IsUpperSet (f i)) : IsUpperSet (⋂ i, f i) :=
#print axioms isUpperSet_iInter
  isUpperSet_sInter <| forall_mem_range.2 hf

@[to_dual]
theorem isUpperSet_iInter₂ {f : ∀ i, κ i → Set α} (hf : ∀ i j, IsUpperSet (f i j)) :
    IsUpperSet (⋂ (i) (j), f i j) :=
  isUpperSet_iInter fun i => isUpperSet_iInter <| hf i

@[to_dual (attr := simp)]
theorem isUpperSet_preimage_ofDual_iff : IsUpperSet (ofDual ⁻¹' s) ↔ IsLowerSet s :=
#print axioms isUpperSet_preimage_ofDual_iff
  Iff.rfl

@[to_dual (attr := simp)]
theorem isUpperSet_preimage_toDual_iff {s : Set αᵒᵈ} : IsUpperSet (toDual ⁻¹' s) ↔ IsLowerSet s :=
#print axioms isUpperSet_preimage_toDual_iff
  Iff.rfl

@[to_dual] alias ⟨_, IsUpperSet.toDual⟩ := isLowerSet_preimage_ofDual_iff
@[to_dual] alias ⟨_, IsUpperSet.ofDual⟩ := isLowerSet_preimage_toDual_iff

@[to_dual]
lemma IsUpperSet.isLowerSet_preimage_coe (hs : IsUpperSet s) :
#print axioms IsUpperSet.isLowerSet_preimage_coe
    IsLowerSet ((↑) ⁻¹' t : Set s) ↔ ∀ b ∈ s, ∀ c ∈ t, b ≤ c → b ∈ t := by aesop

@[to_dual]
lemma IsUpperSet.sdiff (hs : IsUpperSet s) (ht : ∀ b ∈ s, ∀ c ∈ t, b ≤ c → b ∈ t) :
#print axioms IsUpperSet.sdiff
    IsUpperSet (s \ t) :=
  fun _b _c hbc hb ↦ ⟨hs hbc hb.1, fun hc ↦ hb.2 <| ht _ hb.1 _ hc hbc⟩

@[to_dual]
lemma IsUpperSet.sdiff_of_isLowerSet (hs : IsUpperSet s) (ht : IsLowerSet t) : IsUpperSet (s \ t) :=
#print axioms IsUpperSet.sdiff_of_isLowerSet
  hs.sdiff <| by aesop

@[to_dual]
lemma IsUpperSet.erase (hs : IsUpperSet s) (has : ∀ b ∈ s, b ≤ a → b = a) : IsUpperSet (s \ {a}) :=
#print axioms IsUpperSet.erase
  hs.sdiff <| by simpa using has

end LE

section Preorder

variable [Preorder α] [Preorder β] {s : Set α} {p : α → Prop} (a : α)

theorem isUpperSet_Ici : IsUpperSet (Ici a) := fun _ _ => ge_trans
#print axioms isUpperSet_Ici

theorem isLowerSet_Iic : IsLowerSet (Iic a) := fun _ _ => le_trans
#print axioms isLowerSet_Iic

theorem isUpperSet_Ioi : IsUpperSet (Ioi a) := fun _ _ => flip lt_of_lt_of_le
#print axioms isUpperSet_Ioi

theorem isLowerSet_Iio : IsLowerSet (Iio a) := fun _ _ => lt_of_le_of_lt
#print axioms isLowerSet_Iio

theorem isUpperSet_iff_Ici_subset : IsUpperSet s ↔ ∀ ⦃a⦄, a ∈ s → Ici a ⊆ s := by
#print axioms isUpperSet_iff_Ici_subset
  simp [IsUpperSet, subset_def, @forall_swap (_ ∈ s)]

theorem isLowerSet_iff_Iic_subset : IsLowerSet s ↔ ∀ ⦃a⦄, a ∈ s → Iic a ⊆ s := by
#print axioms isLowerSet_iff_Iic_subset
  simp [IsLowerSet, subset_def, @forall_swap (_ ∈ s)]

alias ⟨IsUpperSet.Ici_subset, _⟩ := isUpperSet_iff_Ici_subset

alias ⟨IsLowerSet.Iic_subset, _⟩ := isLowerSet_iff_Iic_subset

theorem IsUpperSet.Ioi_subset (h : IsUpperSet s) ⦃a⦄ (ha : a ∈ s) : Ioi a ⊆ s :=
#print axioms IsUpperSet.Ioi_subset
  Ioi_subset_Ici_self.trans <| h.Ici_subset ha

theorem IsLowerSet.Iio_subset (h : IsLowerSet s) ⦃a⦄ (ha : a ∈ s) : Iio a ⊆ s :=
#print axioms IsLowerSet.Iio_subset
  h.toDual.Ioi_subset ha

theorem IsUpperSet.ordConnected (h : IsUpperSet s) : s.OrdConnected :=
#print axioms IsUpperSet.ordConnected
  ⟨fun _ ha _ _ => Icc_subset_Ici_self.trans <| h.Ici_subset ha⟩

theorem IsLowerSet.ordConnected (h : IsLowerSet s) : s.OrdConnected :=
#print axioms IsLowerSet.ordConnected
  ⟨fun _ _ _ hb => Icc_subset_Iic_self.trans <| h.Iic_subset hb⟩

theorem IsUpperSet.preimage (hs : IsUpperSet s) {f : β → α} (hf : Monotone f) :
#print axioms IsUpperSet.preimage
    IsUpperSet (f ⁻¹' s : Set β) := fun _ _ h => hs <| hf h

theorem IsLowerSet.preimage (hs : IsLowerSet s) {f : β → α} (hf : Monotone f) :
#print axioms IsLowerSet.preimage
    IsLowerSet (f ⁻¹' s : Set β) := fun _ _ h => hs <| hf h

@[to_dual]
theorem IsUpperSet.image (hs : IsUpperSet s) (f : α ≃o β) : IsUpperSet (f '' s : Set β) := by
#print axioms IsUpperSet.image
  change IsUpperSet ((f : α ≃ β) '' s)
  rw [Equiv.image_eq_preimage_symm]
  exact hs.preimage f.symm.monotone

theorem OrderEmbedding.image_Ici (e : α ↪o β) (he : IsUpperSet (range e)) (a : α) :
#print axioms OrderEmbedding.image_Ici
    e '' Ici a = Ici (e a) := by
  rw [← e.preimage_Ici, image_preimage_eq_inter_range,
    inter_eq_left.2 <| he.Ici_subset (mem_range_self _)]

theorem OrderEmbedding.image_Iic (e : α ↪o β) (he : IsLowerSet (range e)) (a : α) :
#print axioms OrderEmbedding.image_Iic
    e '' Iic a = Iic (e a) :=
  e.dual.image_Ici he a

theorem OrderEmbedding.image_Ioi (e : α ↪o β) (he : IsUpperSet (range e)) (a : α) :
#print axioms OrderEmbedding.image_Ioi
    e '' Ioi a = Ioi (e a) := by
  rw [← e.preimage_Ioi, image_preimage_eq_inter_range,
    inter_eq_left.2 <| he.Ioi_subset (mem_range_self _)]

theorem OrderEmbedding.image_Iio (e : α ↪o β) (he : IsLowerSet (range e)) (a : α) :
#print axioms OrderEmbedding.image_Iio
    e '' Iio a = Iio (e a) :=
  e.dual.image_Ioi he a

@[simp]
theorem Set.monotone_mem : Monotone (· ∈ s) ↔ IsUpperSet s :=
#print axioms Set.monotone_mem
  Iff.rfl

@[simp]
theorem Set.antitone_mem : Antitone (· ∈ s) ↔ IsLowerSet s :=
#print axioms Set.antitone_mem
  forall_swap

@[simp]
theorem isUpperSet_setOf : IsUpperSet { a | p a } ↔ Monotone p :=
#print axioms isUpperSet_setOf
  Iff.rfl

@[simp]
theorem isLowerSet_setOf : IsLowerSet { a | p a } ↔ Antitone p :=
#print axioms isLowerSet_setOf
  forall_swap

lemma IsUpperSet.upperBounds_subset (hs : IsUpperSet s) : s.Nonempty → upperBounds s ⊆ s :=
#print axioms IsUpperSet.upperBounds_subset
  fun ⟨_a, ha⟩ _b hb ↦ hs (hb ha) ha

lemma IsLowerSet.lowerBounds_subset (hs : IsLowerSet s) : s.Nonempty → lowerBounds s ⊆ s :=
#print axioms IsLowerSet.lowerBounds_subset
  fun ⟨_a, ha⟩ _b hb ↦ hs (hb ha) ha

section OrderTop

variable [OrderTop α]

@[to_dual]
theorem IsLowerSet.top_mem (hs : IsLowerSet s) : ⊤ ∈ s ↔ s = univ :=
#print axioms IsLowerSet.top_mem
  ⟨fun h => eq_univ_of_forall fun _ => hs le_top h, fun h => h.symm ▸ mem_univ _⟩

@[to_dual]
theorem IsUpperSet.top_mem (hs : IsUpperSet s) : ⊤ ∈ s ↔ s.Nonempty :=
#print axioms IsUpperSet.top_mem
  ⟨fun h => ⟨_, h⟩, fun ⟨_a, ha⟩ => hs le_top ha⟩

@[to_dual]
theorem IsUpperSet.top_notMem (hs : IsUpperSet s) : ⊤ ∉ s ↔ s = ∅ :=
#print axioms IsUpperSet.top_notMem
  hs.top_mem.not.trans not_nonempty_iff_eq_empty

end OrderTop

section NoMaxOrder

variable [NoMaxOrder α]

theorem IsUpperSet.not_bddAbove (hs : IsUpperSet s) : s.Nonempty → ¬BddAbove s := by
#print axioms IsUpperSet.not_bddAbove
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hc⟩ := exists_gt b
  exact hc.not_ge (hb <| hs ((hb ha).trans hc.le) ha)

theorem not_bddAbove_Ici : ¬BddAbove (Ici a) :=
#print axioms not_bddAbove_Ici
  (isUpperSet_Ici _).not_bddAbove nonempty_Ici

theorem not_bddAbove_Ioi : ¬BddAbove (Ioi a) :=
#print axioms not_bddAbove_Ioi
  (isUpperSet_Ioi _).not_bddAbove nonempty_Ioi

end NoMaxOrder

section NoMinOrder

variable [NoMinOrder α]

theorem IsLowerSet.not_bddBelow (hs : IsLowerSet s) : s.Nonempty → ¬BddBelow s := by
#print axioms IsLowerSet.not_bddBelow
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hc⟩ := exists_lt b
  exact hc.not_ge (hb <| hs (hc.le.trans <| hb ha) ha)

theorem not_bddBelow_Iic : ¬BddBelow (Iic a) :=
#print axioms not_bddBelow_Iic
  (isLowerSet_Iic _).not_bddBelow nonempty_Iic

theorem not_bddBelow_Iio : ¬BddBelow (Iio a) :=
#print axioms not_bddBelow_Iio
  (isLowerSet_Iio _).not_bddBelow nonempty_Iio

end NoMinOrder

end Preorder

section PartialOrder

variable [PartialOrder α] {s : Set α}

@[to_dual]
theorem isUpperSet_iff_forall_lt : IsUpperSet s ↔ ∀ ⦃a b : α⦄, a < b → a ∈ s → b ∈ s :=
#print axioms isUpperSet_iff_forall_lt
  forall_congr' fun a => by simp [le_iff_eq_or_lt, or_imp, forall_and]

theorem isUpperSet_iff_Ioi_subset : IsUpperSet s ↔ ∀ ⦃a⦄, a ∈ s → Ioi a ⊆ s := by
#print axioms isUpperSet_iff_Ioi_subset
  simp [isUpperSet_iff_forall_lt, subset_def, @forall_swap (_ ∈ s)]

theorem isLowerSet_iff_Iio_subset : IsLowerSet s ↔ ∀ ⦃a⦄, a ∈ s → Iio a ⊆ s := by
#print axioms isLowerSet_iff_Iio_subset
  simp [isLowerSet_iff_forall_lt, subset_def, @forall_swap (_ ∈ s)]

end PartialOrder

section LinearOrder

variable [LinearOrder α] {s t : Set α}

@[to_dual]
theorem IsUpperSet.total (hs : IsUpperSet s) (ht : IsUpperSet t) : s ⊆ t ∨ t ⊆ s := by
#print axioms IsUpperSet.total
  by_contra! h
  simp_rw [Set.not_subset] at h
  obtain ⟨⟨a, has, hat⟩, b, hbt, hbs⟩ := h
  obtain hab | hba := le_total a b
  · exact hbs (hs hab has)
  · exact hat (ht hba hbt)

theorem IsUpperSet.eq_empty_or_Ici [WellFoundedLT α] (h : IsUpperSet s) :
#print axioms IsUpperSet.eq_empty_or_Ici
    s = ∅ ∨ (∃ a, s = Set.Ici a) := by
  refine or_iff_not_imp_left.2 fun ha ↦ ?_
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 ha
  exact ⟨_, Set.ext fun b ↦ ⟨wellFounded_lt.min_le, (h · <| wellFounded_lt.min_mem _ ⟨a, ha⟩)⟩⟩

theorem IsLowerSet.eq_empty_or_Iic [WellFoundedGT α] (h : IsLowerSet s) :
#print axioms IsLowerSet.eq_empty_or_Iic
    s = ∅ ∨ (∃ a, s = Set.Iic a) :=
  IsUpperSet.eq_empty_or_Ici (α := αᵒᵈ) h

theorem IsLowerSet.eq_univ_or_Iio [WellFoundedLT α] (h : IsLowerSet s) :
#print axioms IsLowerSet.eq_univ_or_Iio
    s = .univ ∨ (∃ a, s = Set.Iio a) := by
  simp_rw [← @compl_inj_iff _ s]
  simpa using h.compl.eq_empty_or_Ici

theorem IsUpperSet.eq_univ_or_Ioi [WellFoundedGT α] (h : IsUpperSet s) :
#print axioms IsUpperSet.eq_univ_or_Ioi
    s = .univ ∨ (∃ a, s = Set.Ioi a) :=
  IsLowerSet.eq_univ_or_Iio (α := αᵒᵈ) h

end LinearOrder

#print axioms isUpperSet_empty
#print axioms isUpperSet_univ
#print axioms IsUpperSet.compl
#print axioms isUpperSet_compl
#print axioms IsUpperSet.union
#print axioms IsUpperSet.inter
#print axioms isUpperSet_sUnion
#print axioms isUpperSet_iUnion
#print axioms isUpperSet_iUnion
#print axioms isUpperSet_sInter
#print axioms isUpperSet_iInter
#print axioms isUpperSet_iInter
#print axioms isUpperSet_preimage_ofDual_iff
#print axioms isUpperSet_preimage_toDual_iff
#print axioms IsUpperSet.isLowerSet_preimage_coe
#print axioms IsUpperSet.sdiff
#print axioms IsUpperSet.sdiff_of_isLowerSet
#print axioms IsUpperSet.erase
#print axioms isUpperSet_Ici
#print axioms isLowerSet_Iic
#print axioms isUpperSet_Ioi
#print axioms isLowerSet_Iio
#print axioms isUpperSet_iff_Ici_subset
#print axioms isLowerSet_iff_Iic_subset
#print axioms IsUpperSet.Ioi_subset
#print axioms IsLowerSet.Iio_subset
#print axioms IsUpperSet.ordConnected
#print axioms IsLowerSet.ordConnected
#print axioms IsUpperSet.preimage
#print axioms IsLowerSet.preimage
#print axioms IsUpperSet.image
#print axioms OrderEmbedding.image_Ici
#print axioms OrderEmbedding.image_Iic
#print axioms OrderEmbedding.image_Ioi
#print axioms OrderEmbedding.image_Iio
#print axioms Set.monotone_mem
#print axioms Set.antitone_mem
#print axioms isUpperSet_setOf
#print axioms isLowerSet_setOf
#print axioms IsUpperSet.upperBounds_subset
#print axioms IsLowerSet.lowerBounds_subset
#print axioms IsLowerSet.top_mem
#print axioms IsUpperSet.top_mem
#print axioms IsUpperSet.top_notMem
#print axioms IsUpperSet.not_bddAbove
#print axioms not_bddAbove_Ici
#print axioms not_bddAbove_Ioi
#print axioms IsLowerSet.not_bddBelow
#print axioms not_bddBelow_Iic
#print axioms not_bddBelow_Iio
#print axioms isUpperSet_iff_forall_lt
#print axioms isUpperSet_iff_Ioi_subset
#print axioms isLowerSet_iff_Iio_subset
#print axioms IsUpperSet.total
#print axioms IsUpperSet.eq_empty_or_Ici
#print axioms IsLowerSet.eq_empty_or_Iic
#print axioms IsLowerSet.eq_univ_or_Iio
#print axioms IsUpperSet.eq_univ_or_Ioi

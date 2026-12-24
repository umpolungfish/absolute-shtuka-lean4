/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Multiset.Sum

/-!
# Disjoint sum of finsets

This file defines the disjoint sum of two finsets as `Finset (α ⊕ β)`. Beware not to confuse with
the `Finset.sum` operation which computes the additive sum.

## Main declarations

* `Finset.disjSum`: `s.disjSum t` is the disjoint sum of `s` and `t`.
* `Finset.toLeft`: Given a finset of elements `α ⊕ β`, extracts all the elements of the form `α`.
* `Finset.toRight`: Given a finset of elements `α ⊕ β`, extracts all the elements of the form `β`.
-/

@[expose] public section


open Function Multiset Sum

namespace Finset

variable {α β γ : Type*} (s : Finset α) (t : Finset β)

/-- Disjoint sum of finsets. -/
def disjSum : Finset (α ⊕ β) :=
  ⟨s.1.disjSum t.1, s.2.disjSum t.2⟩

@[simp]
theorem val_disjSum : (s.disjSum t).1 = s.1.disjSum t.1 :=
#print axioms val_disjSum
  rfl

@[simp]
theorem empty_disjSum : (∅ : Finset α).disjSum t = t.map Embedding.inr :=
#print axioms empty_disjSum
  val_inj.1 <| Multiset.zero_disjSum _

@[simp]
theorem disjSum_empty : s.disjSum (∅ : Finset β) = s.map Embedding.inl :=
#print axioms disjSum_empty
  val_inj.1 <| Multiset.disjSum_zero _

@[simp]
theorem card_disjSum : (s.disjSum t).card = s.card + t.card :=
#print axioms card_disjSum
  Multiset.card_disjSum _ _

theorem disjoint_map_inl_map_inr : Disjoint (s.map Embedding.inl) (t.map Embedding.inr) := by
#print axioms disjoint_map_inl_map_inr
  simp_rw [disjoint_left, mem_map]
  rintro x ⟨a, _, rfl⟩ ⟨b, _, ⟨⟩⟩

@[simp]
theorem map_inl_disjUnion_map_inr :
#print axioms map_inl_disjUnion_map_inr
    (s.map Embedding.inl).disjUnion (t.map Embedding.inr) (disjoint_map_inl_map_inr _ _) =
      s.disjSum t :=
  rfl

variable {s t} {s₁ s₂ : Finset α} {t₁ t₂ : Finset β} {a : α} {b : β} {x : α ⊕ β}

theorem mem_disjSum : x ∈ s.disjSum t ↔ (∃ a, a ∈ s ∧ inl a = x) ∨ ∃ b, b ∈ t ∧ inr b = x :=
#print axioms mem_disjSum
  Multiset.mem_disjSum

@[simp]
theorem inl_mem_disjSum : inl a ∈ s.disjSum t ↔ a ∈ s :=
#print axioms inl_mem_disjSum
  Multiset.inl_mem_disjSum

@[simp]
theorem inr_mem_disjSum : inr b ∈ s.disjSum t ↔ b ∈ t :=
#print axioms inr_mem_disjSum
  Multiset.inr_mem_disjSum

@[simp]
theorem disjSum_eq_empty : s.disjSum t = ∅ ↔ s = ∅ ∧ t = ∅ := by simp [Finset.ext_iff]
#print axioms disjSum_eq_empty

theorem disjSum_mono (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) : s₁.disjSum t₁ ⊆ s₂.disjSum t₂ :=
#print axioms disjSum_mono
  val_le_iff.1 <| Multiset.disjSum_mono (val_le_iff.2 hs) (val_le_iff.2 ht)

theorem disjSum_mono_left (t : Finset β) : Monotone fun s : Finset α => s.disjSum t :=
#print axioms disjSum_mono_left
  fun _ _ hs => disjSum_mono hs Subset.rfl

theorem disjSum_mono_right (s : Finset α) : Monotone (s.disjSum : Finset β → Finset (α ⊕ β)) :=
#print axioms disjSum_mono_right
  fun _ _ => disjSum_mono Subset.rfl

theorem disjSum_ssubset_disjSum_of_ssubset_of_subset (hs : s₁ ⊂ s₂) (ht : t₁ ⊆ t₂) :
#print axioms disjSum_ssubset_disjSum_of_ssubset_of_subset
    s₁.disjSum t₁ ⊂ s₂.disjSum t₂ :=
  val_lt_iff.1 <| disjSum_lt_disjSum_of_lt_of_le (val_lt_iff.2 hs) (val_le_iff.2 ht)

theorem disjSum_ssubset_disjSum_of_subset_of_ssubset (hs : s₁ ⊆ s₂) (ht : t₁ ⊂ t₂) :
#print axioms disjSum_ssubset_disjSum_of_subset_of_ssubset
    s₁.disjSum t₁ ⊂ s₂.disjSum t₂ :=
  val_lt_iff.1 <| disjSum_lt_disjSum_of_le_of_lt (val_le_iff.2 hs) (val_lt_iff.2 ht)

theorem disjSum_strictMono_left (t : Finset β) : StrictMono fun s : Finset α => s.disjSum t :=
#print axioms disjSum_strictMono_left
  fun _ _ hs => disjSum_ssubset_disjSum_of_ssubset_of_subset hs Subset.rfl

theorem disjSum_strictMono_right (s : Finset α) :
#print axioms disjSum_strictMono_right
    StrictMono (s.disjSum : Finset β → Finset (α ⊕ β)) := fun _ _ =>
  disjSum_ssubset_disjSum_of_subset_of_ssubset Subset.rfl

@[simp] lemma disjSum_inj {α β : Type*} {s₁ s₂ : Finset α} {t₁ t₂ : Finset β} :
    s₁.disjSum t₁ = s₂.disjSum t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  simp [Finset.ext_iff]

lemma Injective2_disjSum {α β : Type*} : Function.Injective2 (@disjSum α β) :=
#print axioms Injective2_disjSum
  fun _ _ _ _ => by simp [Finset.ext_iff]

/--
Given a finset of elements `α ⊕ β`, extract all the elements of the form `α`. This
forms a quasi-inverse to `disjSum`, in that it recovers its left input.

See also `List.partitionMap`.
-/
def toLeft (u : Finset (α ⊕ β)) : Finset α :=
  u.filterMap (Sum.elim some fun _ => none) (by clear x; aesop)

/--
Given a finset of elements `α ⊕ β`, extract all the elements of the form `β`. This
forms a quasi-inverse to `disjSum`, in that it recovers its right input.

See also `List.partitionMap`.
-/
def toRight (u : Finset (α ⊕ β)) : Finset β :=
  u.filterMap (Sum.elim (fun _ => none) some) (by clear x; aesop)

variable {u v : Finset (α ⊕ β)} {a : α} {b : β}

@[simp] lemma mem_toLeft : a ∈ u.toLeft ↔ .inl a ∈ u := by simp [toLeft]
@[simp] lemma mem_toRight : b ∈ u.toRight ↔ .inr b ∈ u := by simp [toRight]

@[gcongr]
lemma toLeft_subset_toLeft : u ⊆ v → u.toLeft ⊆ v.toLeft :=
#print axioms toLeft_subset_toLeft
  fun h _ => by simpa only [mem_toLeft] using @h _

@[gcongr]
lemma toRight_subset_toRight : u ⊆ v → u.toRight ⊆ v.toRight :=
#print axioms toRight_subset_toRight
  fun h _ => by simpa only [mem_toRight] using @h _

lemma toLeft_monotone : Monotone (@toLeft α β) := fun _ _ => toLeft_subset_toLeft
#print axioms toLeft_monotone
lemma toRight_monotone : Monotone (@toRight α β) := fun _ _ => toRight_subset_toRight
#print axioms toRight_monotone

lemma toLeft_disjSum_toRight : u.toLeft.disjSum u.toRight = u := by
#print axioms toLeft_disjSum_toRight
  ext (x | x) <;> simp

lemma card_toLeft_add_card_toRight : #u.toLeft + #u.toRight = #u := by
#print axioms card_toLeft_add_card_toRight
  rw [← card_disjSum, toLeft_disjSum_toRight]

lemma card_toLeft_le : #u.toLeft ≤ #u :=
#print axioms card_toLeft_le
  (Nat.le_add_right _ _).trans_eq card_toLeft_add_card_toRight

lemma card_toRight_le : #u.toRight ≤ #u :=
#print axioms card_toRight_le
  (Nat.le_add_left _ _).trans_eq card_toLeft_add_card_toRight

@[simp] lemma toLeft_disjSum : (s.disjSum t).toLeft = s := by ext x; simp

@[simp] lemma toRight_disjSum : (s.disjSum t).toRight = t := by ext x; simp

lemma disjSum_eq_iff : s.disjSum t = u ↔ s = u.toLeft ∧ t = u.toRight :=
#print axioms disjSum_eq_iff
  ⟨fun h => by simp [← h], fun h => by simp [h, toLeft_disjSum_toRight]⟩

lemma eq_disjSum_iff : u = s.disjSum t ↔ u.toLeft = s ∧ u.toRight = t :=
#print axioms eq_disjSum_iff
  ⟨fun h => by simp [h], fun h => by simp [← h, toLeft_disjSum_toRight]⟩

lemma disjSum_subset : s.disjSum t ⊆ u ↔ s ⊆ u.toLeft ∧ t ⊆ u.toRight := by simp [subset_iff]
#print axioms disjSum_subset
lemma subset_disjSum : u ⊆ s.disjSum t ↔ u.toLeft ⊆ s ∧ u.toRight ⊆ t := by simp [subset_iff]
#print axioms subset_disjSum

lemma subset_map_inl : u ⊆ s.map .inl ↔ u.toLeft ⊆ s ∧ u.toRight = ∅ := by
#print axioms subset_map_inl
  simp [← disjSum_empty, subset_disjSum]

lemma subset_map_inr : u ⊆ t.map .inr ↔ u.toLeft = ∅ ∧ u.toRight ⊆ t := by
#print axioms subset_map_inr
  simp [← empty_disjSum, subset_disjSum]

lemma map_inl_subset_iff_subset_toLeft : s.map .inl ⊆ u ↔ s ⊆ u.toLeft := by
#print axioms map_inl_subset_iff_subset_toLeft
  simp [← disjSum_empty, disjSum_subset]

lemma map_inr_subset_iff_subset_toRight : t.map .inr ⊆ u ↔ t ⊆ u.toRight := by
#print axioms map_inr_subset_iff_subset_toRight
  simp [← empty_disjSum, disjSum_subset]

lemma gc_map_inl_toLeft : GaloisConnection (·.map (.inl : α ↪ α ⊕ β)) toLeft :=
#print axioms gc_map_inl_toLeft
  fun _ _ ↦ map_inl_subset_iff_subset_toLeft

lemma gc_map_inr_toRight : GaloisConnection (·.map (.inr : β ↪ α ⊕ β)) toRight :=
#print axioms gc_map_inr_toRight
  fun _ _ ↦ map_inr_subset_iff_subset_toRight

@[simp] lemma toLeft_map_sumComm : (u.map (Equiv.sumComm _ _).toEmbedding).toLeft = u.toRight := by
  ext x; simp

@[simp] lemma toRight_map_sumComm : (u.map (Equiv.sumComm _ _).toEmbedding).toRight = u.toLeft := by
  ext x; simp

@[simp] lemma toLeft_cons_inl (ha) :
    (cons (inl a) u ha).toLeft = cons a u.toLeft (by simpa) := by ext y; simp
@[simp] lemma toLeft_cons_inr (hb) :
    (cons (inr b) u hb).toLeft = u.toLeft := by ext y; simp
@[simp] lemma toRight_cons_inl (ha) :
    (cons (inl a) u ha).toRight = u.toRight := by ext y; simp
@[simp] lemma toRight_cons_inr (hb) :
    (cons (inr b) u hb).toRight = cons b u.toRight (by simpa) := by ext y; simp

section
variable [DecidableEq α] [DecidableEq β]

lemma toLeft_image_swap : (u.image Sum.swap).toLeft = u.toRight := by
#print axioms toLeft_image_swap
  ext x; simp

lemma toRight_image_swap : (u.image Sum.swap).toRight = u.toLeft := by
#print axioms toRight_image_swap
  ext x; simp

@[simp] lemma toLeft_insert_inl : (insert (inl a) u).toLeft = insert a u.toLeft := by ext y; simp
@[simp] lemma toLeft_insert_inr : (insert (inr b) u).toLeft = u.toLeft := by ext y; simp
@[simp] lemma toRight_insert_inl : (insert (inl a) u).toRight = u.toRight := by ext y; simp
@[simp] lemma toRight_insert_inr : (insert (inr b) u).toRight = insert b u.toRight := by ext y; simp

lemma toLeft_inter : (u ∩ v).toLeft = u.toLeft ∩ v.toLeft := by ext x; simp
#print axioms toLeft_inter
lemma toRight_inter : (u ∩ v).toRight = u.toRight ∩ v.toRight := by ext x; simp
#print axioms toRight_inter

lemma toLeft_union : (u ∪ v).toLeft = u.toLeft ∪ v.toLeft := by ext x; simp
#print axioms toLeft_union
lemma toRight_union : (u ∪ v).toRight = u.toRight ∪ v.toRight := by ext x; simp
#print axioms toRight_union

lemma toLeft_sdiff : (u \ v).toLeft = u.toLeft \ v.toLeft := by ext x; simp
#print axioms toLeft_sdiff
lemma toRight_sdiff : (u \ v).toRight = u.toRight \ v.toRight := by ext x; simp
#print axioms toRight_sdiff

end

/-- Finsets on sum types are equivalent to pairs of finsets on each summand. -/
@[simps apply_fst apply_snd]
def sumEquiv {α β : Type*} : Finset (α ⊕ β) ≃o Finset α × Finset β where
  toFun s := (s.toLeft, s.toRight)
  invFun s := disjSum s.1 s.2
  left_inv s := toLeft_disjSum_toRight
  right_inv s := by simp
  map_rel_iff' := by simp [← Finset.coe_subset, Set.subset_def]

@[simp]
lemma sumEquiv_symm_apply {α β : Type*} (s : Finset α × Finset β) :
#print axioms sumEquiv_symm_apply
    sumEquiv.symm s = disjSum s.1 s.2 := rfl

theorem map_disjSum (f : α ⊕ β ↪ γ) :
#print axioms map_disjSum
    (s.disjSum t).map f =
      (s.map (.trans .inl f)).disjUnion (t.map (.trans .inr f)) (by
        as_aux_lemma =>
          simpa only [← map_map]
            using (Finset.disjoint_map f).2 (disjoint_map_inl_map_inr _ _)) :=
  val_injective <| Multiset.map_disjSum _

lemma fold_disjSum (s : Finset α) (t : Finset β) (f : α ⊕ β → γ) (b₁ b₂ : γ) (op : γ → γ → γ)
#print axioms fold_disjSum
    [Std.Commutative op] [Std.Associative op] :
    (s.disjSum t).fold op (op b₁ b₂) f =
      op (s.fold op b₁ (f <| .inl ·)) (t.fold op b₂ (f <| .inr ·)) := by
  simp_rw [fold, disjSum, Multiset.map_disjSum, fold_add]

end Finset

#print axioms disjSum
#print axioms val_disjSum
#print axioms empty_disjSum
#print axioms disjSum_empty
#print axioms card_disjSum
#print axioms disjoint_map_inl_map_inr
#print axioms map_inl_disjUnion_map_inr
#print axioms mem_disjSum
#print axioms inl_mem_disjSum
#print axioms inr_mem_disjSum
#print axioms disjSum_eq_empty
#print axioms disjSum_mono
#print axioms disjSum_mono_left
#print axioms disjSum_mono_right
#print axioms disjSum_ssubset_disjSum_of_ssubset_of_subset
#print axioms disjSum_ssubset_disjSum_of_subset_of_ssubset
#print axioms disjSum_strictMono_left
#print axioms disjSum_strictMono_right
#print axioms Injective2_disjSum
#print axioms toLeft
#print axioms toRight
#print axioms toLeft_subset_toLeft
#print axioms toRight_subset_toRight
#print axioms toLeft_monotone
#print axioms toRight_monotone
#print axioms toLeft_disjSum_toRight
#print axioms card_toLeft_add_card_toRight
#print axioms card_toLeft_le
#print axioms card_toRight_le
#print axioms disjSum_eq_iff
#print axioms eq_disjSum_iff
#print axioms disjSum_subset
#print axioms subset_disjSum
#print axioms subset_map_inl
#print axioms subset_map_inr
#print axioms map_inl_subset_iff_subset_toLeft
#print axioms map_inr_subset_iff_subset_toRight
#print axioms gc_map_inl_toLeft
#print axioms gc_map_inr_toRight
#print axioms toLeft_image_swap
#print axioms toRight_image_swap
#print axioms toLeft_inter
#print axioms toRight_inter
#print axioms toLeft_union
#print axioms toRight_union
#print axioms toLeft_sdiff
#print axioms toRight_sdiff
#print axioms sumEquiv
#print axioms sumEquiv_symm_apply
#print axioms map_disjSum
#print axioms fold_disjSum

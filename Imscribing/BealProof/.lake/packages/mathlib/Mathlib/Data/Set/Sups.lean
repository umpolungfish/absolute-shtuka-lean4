/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.Set.NAry
public import Mathlib.Order.SupClosed
public import Mathlib.Order.UpperLower.Closure

/-!
# Set family operations

This file defines a few binary operations on `Set α` for use in set family combinatorics.

## Main declarations

* `s ⊻ t`: Set of elements of the form `a ⊔ b` where `a ∈ s`, `b ∈ t`.
* `s ⊼ t`: Set of elements of the form `a ⊓ b` where `a ∈ s`, `b ∈ t`.

## Notation

We define the following notation in scope `SetFamily`:
* `s ⊻ t`
* `s ⊼ t`

## References

[B. Bollobás, *Combinatorics*][bollobas1986]
-/

@[expose] public section


open Function

variable {F α β : Type*}

/-- Notation typeclass for pointwise supremum `⊻`. -/
class HasSups (α : Type*) where
  /-- The point-wise supremum `a ⊔ b` of `a, b : α`. -/
  sups : α → α → α

/-- Notation typeclass for pointwise infimum `⊼`. -/
class HasInfs (α : Type*) where
  /-- The point-wise infimum `a ⊓ b` of `a, b : α`. -/
  infs : α → α → α

-- This notation is meant to have higher precedence than `⊔` and `⊓`, but still within the
-- realm of other binary notation.
@[inherit_doc]
infixl:74 " ⊻ " => HasSups.sups

@[inherit_doc]
infixl:75 " ⊼ " => HasInfs.infs

namespace Set

section Sups
variable [SemilatticeSup α] [SemilatticeSup β] [FunLike F α β] [SupHomClass F α β]
variable (s s₁ s₂ t t₁ t₂ u v : Set α)

/-- `s ⊻ t` is the set of elements of the form `a ⊔ b` where `a ∈ s`, `b ∈ t`. -/
protected def hasSups : HasSups (Set α) :=
  ⟨image2 (· ⊔ ·)⟩

scoped[SetFamily] attribute [instance] Set.hasSups

open SetFamily

variable {s s₁ s₂ t t₁ t₂ u} {a b c : α}

@[simp]
theorem mem_sups : c ∈ s ⊻ t ↔ ∃ a ∈ s, ∃ b ∈ t, a ⊔ b = c := by simp [(· ⊻ ·)]
#print axioms mem_sups

theorem sup_mem_sups : a ∈ s → b ∈ t → a ⊔ b ∈ s ⊻ t :=
#print axioms sup_mem_sups
  mem_image2_of_mem

theorem sups_subset : s₁ ⊆ s₂ → t₁ ⊆ t₂ → s₁ ⊻ t₁ ⊆ s₂ ⊻ t₂ :=
#print axioms sups_subset
  image2_subset

theorem sups_subset_left : t₁ ⊆ t₂ → s ⊻ t₁ ⊆ s ⊻ t₂ :=
#print axioms sups_subset_left
  image2_subset_left

theorem sups_subset_right : s₁ ⊆ s₂ → s₁ ⊻ t ⊆ s₂ ⊻ t :=
#print axioms sups_subset_right
  image2_subset_right

theorem image_subset_sups_left : b ∈ t → (fun a => a ⊔ b) '' s ⊆ s ⊻ t :=
#print axioms image_subset_sups_left
  image_subset_image2_left

theorem image_subset_sups_right : a ∈ s → (· ⊔ ·) a '' t ⊆ s ⊻ t :=
#print axioms image_subset_sups_right
  image_subset_image2_right

theorem forall_sups_iff {p : α → Prop} : (∀ c ∈ s ⊻ t, p c) ↔ ∀ a ∈ s, ∀ b ∈ t, p (a ⊔ b) :=
#print axioms forall_sups_iff
  forall_mem_image2

@[simp]
theorem sups_subset_iff : s ⊻ t ⊆ u ↔ ∀ a ∈ s, ∀ b ∈ t, a ⊔ b ∈ u :=
#print axioms sups_subset_iff
  image2_subset_iff

@[simp]
theorem sups_nonempty : (s ⊻ t).Nonempty ↔ s.Nonempty ∧ t.Nonempty :=
#print axioms sups_nonempty
  image2_nonempty_iff

protected theorem Nonempty.sups : s.Nonempty → t.Nonempty → (s ⊻ t).Nonempty :=
#print axioms Nonempty.sups
  Nonempty.image2

theorem Nonempty.of_sups_left : (s ⊻ t).Nonempty → s.Nonempty :=
#print axioms Nonempty.of_sups_left
  Nonempty.of_image2_left

theorem Nonempty.of_sups_right : (s ⊻ t).Nonempty → t.Nonempty :=
#print axioms Nonempty.of_sups_right
  Nonempty.of_image2_right

@[simp]
theorem empty_sups : ∅ ⊻ t = ∅ :=
#print axioms empty_sups
  image2_empty_left

@[simp]
theorem sups_empty : s ⊻ ∅ = ∅ :=
#print axioms sups_empty
  image2_empty_right

@[simp]
theorem sups_eq_empty : s ⊻ t = ∅ ↔ s = ∅ ∨ t = ∅ :=
#print axioms sups_eq_empty
  image2_eq_empty_iff

@[simp]
theorem singleton_sups : {a} ⊻ t = t.image fun b => a ⊔ b :=
#print axioms singleton_sups
  image2_singleton_left

@[simp]
theorem sups_singleton : s ⊻ {b} = s.image fun a => a ⊔ b :=
#print axioms sups_singleton
  image2_singleton_right

theorem singleton_sups_singleton : ({a} ⊻ {b} : Set α) = {a ⊔ b} :=
#print axioms singleton_sups_singleton
  image2_singleton

theorem sups_union_left : (s₁ ∪ s₂) ⊻ t = s₁ ⊻ t ∪ s₂ ⊻ t :=
#print axioms sups_union_left
  image2_union_left

theorem sups_union_right : s ⊻ (t₁ ∪ t₂) = s ⊻ t₁ ∪ s ⊻ t₂ :=
#print axioms sups_union_right
  image2_union_right

theorem sups_inter_subset_left : (s₁ ∩ s₂) ⊻ t ⊆ s₁ ⊻ t ∩ s₂ ⊻ t :=
#print axioms sups_inter_subset_left
  image2_inter_subset_left

theorem sups_inter_subset_right : s ⊻ (t₁ ∩ t₂) ⊆ s ⊻ t₁ ∩ s ⊻ t₂ :=
#print axioms sups_inter_subset_right
  image2_inter_subset_right

lemma image_sups (f : F) (s t : Set α) : f '' (s ⊻ t) = f '' s ⊻ f '' t :=
#print axioms image_sups
  image_image2_distrib <| map_sup f

lemma subset_sups_self : s ⊆ s ⊻ s := fun _a ha ↦ mem_sups.2 ⟨_, ha, _, ha, sup_idem _⟩
#print axioms subset_sups_self
lemma sups_subset_self : s ⊻ s ⊆ s ↔ SupClosed s := sups_subset_iff
#print axioms sups_subset_self

@[simp] lemma sups_eq_self : s ⊻ s = s ↔ SupClosed s :=
  subset_sups_self.le.ge_iff_eq'.symm.trans sups_subset_self

lemma sep_sups_le (s t : Set α) (a : α) :
#print axioms sep_sups_le
    {b ∈ s ⊻ t | b ≤ a} = {b ∈ s | b ≤ a} ⊻ {b ∈ t | b ≤ a} := by ext; aesop

variable (s t u)

theorem iUnion_image_sup_left : ⋃ a ∈ s, (· ⊔ ·) a '' t = s ⊻ t :=
#print axioms iUnion_image_sup_left
  iUnion_image_left _

theorem iUnion_image_sup_right : ⋃ b ∈ t, (· ⊔ b) '' s = s ⊻ t :=
#print axioms iUnion_image_sup_right
  iUnion_image_right _

@[simp]
theorem image_sup_prod (s t : Set α) : Set.image2 (· ⊔ ·) s t = s ⊻ t := rfl
#print axioms image_sup_prod

theorem sups_assoc : s ⊻ t ⊻ u = s ⊻ (t ⊻ u) := image2_assoc sup_assoc
#print axioms sups_assoc

theorem sups_comm : s ⊻ t = t ⊻ s := image2_comm sup_comm
#print axioms sups_comm

theorem sups_left_comm : s ⊻ (t ⊻ u) = t ⊻ (s ⊻ u) :=
#print axioms sups_left_comm
  image2_left_comm sup_left_comm

theorem sups_right_comm : s ⊻ t ⊻ u = s ⊻ u ⊻ t :=
#print axioms sups_right_comm
  image2_right_comm sup_right_comm

theorem sups_sups_sups_comm : s ⊻ t ⊻ (u ⊻ v) = s ⊻ u ⊻ (t ⊻ v) :=
#print axioms sups_sups_sups_comm
  image2_image2_image2_comm sup_sup_sup_comm

end Sups

section Infs

variable [SemilatticeInf α] [SemilatticeInf β] [FunLike F α β] [InfHomClass F α β]
variable (s s₁ s₂ t t₁ t₂ u v : Set α)

/-- `s ⊼ t` is the set of elements of the form `a ⊓ b` where `a ∈ s`, `b ∈ t`. -/
protected def hasInfs : HasInfs (Set α) :=
  ⟨image2 (· ⊓ ·)⟩

scoped[SetFamily] attribute [instance] Set.hasInfs

open SetFamily

variable {s s₁ s₂ t t₁ t₂ u} {a b c : α}

@[simp]
theorem mem_infs : c ∈ s ⊼ t ↔ ∃ a ∈ s, ∃ b ∈ t, a ⊓ b = c := by simp [(· ⊼ ·)]
#print axioms mem_infs

theorem inf_mem_infs : a ∈ s → b ∈ t → a ⊓ b ∈ s ⊼ t :=
#print axioms inf_mem_infs
  mem_image2_of_mem

theorem infs_subset : s₁ ⊆ s₂ → t₁ ⊆ t₂ → s₁ ⊼ t₁ ⊆ s₂ ⊼ t₂ :=
#print axioms infs_subset
  image2_subset

theorem infs_subset_left : t₁ ⊆ t₂ → s ⊼ t₁ ⊆ s ⊼ t₂ :=
#print axioms infs_subset_left
  image2_subset_left

theorem infs_subset_right : s₁ ⊆ s₂ → s₁ ⊼ t ⊆ s₂ ⊼ t :=
#print axioms infs_subset_right
  image2_subset_right

theorem image_subset_infs_left : b ∈ t → (fun a => a ⊓ b) '' s ⊆ s ⊼ t :=
#print axioms image_subset_infs_left
  image_subset_image2_left

theorem image_subset_infs_right : a ∈ s → (a ⊓ ·) '' t ⊆ s ⊼ t :=
#print axioms image_subset_infs_right
  image_subset_image2_right

theorem forall_infs_iff {p : α → Prop} : (∀ c ∈ s ⊼ t, p c) ↔ ∀ a ∈ s, ∀ b ∈ t, p (a ⊓ b) :=
#print axioms forall_infs_iff
  forall_mem_image2

@[simp]
theorem infs_subset_iff : s ⊼ t ⊆ u ↔ ∀ a ∈ s, ∀ b ∈ t, a ⊓ b ∈ u :=
#print axioms infs_subset_iff
  image2_subset_iff

@[simp]
theorem infs_nonempty : (s ⊼ t).Nonempty ↔ s.Nonempty ∧ t.Nonempty :=
#print axioms infs_nonempty
  image2_nonempty_iff

protected theorem Nonempty.infs : s.Nonempty → t.Nonempty → (s ⊼ t).Nonempty :=
#print axioms Nonempty.infs
  Nonempty.image2

theorem Nonempty.of_infs_left : (s ⊼ t).Nonempty → s.Nonempty :=
#print axioms Nonempty.of_infs_left
  Nonempty.of_image2_left

theorem Nonempty.of_infs_right : (s ⊼ t).Nonempty → t.Nonempty :=
#print axioms Nonempty.of_infs_right
  Nonempty.of_image2_right

@[simp]
theorem empty_infs : ∅ ⊼ t = ∅ :=
#print axioms empty_infs
  image2_empty_left

@[simp]
theorem infs_empty : s ⊼ ∅ = ∅ :=
#print axioms infs_empty
  image2_empty_right

@[simp]
theorem infs_eq_empty : s ⊼ t = ∅ ↔ s = ∅ ∨ t = ∅ :=
#print axioms infs_eq_empty
  image2_eq_empty_iff

@[simp]
theorem singleton_infs : {a} ⊼ t = t.image fun b => a ⊓ b :=
#print axioms singleton_infs
  image2_singleton_left

@[simp]
theorem infs_singleton : s ⊼ {b} = s.image fun a => a ⊓ b :=
#print axioms infs_singleton
  image2_singleton_right

theorem singleton_infs_singleton : ({a} ⊼ {b} : Set α) = {a ⊓ b} :=
#print axioms singleton_infs_singleton
  image2_singleton

theorem infs_union_left : (s₁ ∪ s₂) ⊼ t = s₁ ⊼ t ∪ s₂ ⊼ t :=
#print axioms infs_union_left
  image2_union_left

theorem infs_union_right : s ⊼ (t₁ ∪ t₂) = s ⊼ t₁ ∪ s ⊼ t₂ :=
#print axioms infs_union_right
  image2_union_right

theorem infs_inter_subset_left : (s₁ ∩ s₂) ⊼ t ⊆ s₁ ⊼ t ∩ s₂ ⊼ t :=
#print axioms infs_inter_subset_left
  image2_inter_subset_left

theorem infs_inter_subset_right : s ⊼ (t₁ ∩ t₂) ⊆ s ⊼ t₁ ∩ s ⊼ t₂ :=
#print axioms infs_inter_subset_right
  image2_inter_subset_right

lemma image_infs (f : F) (s t : Set α) : f '' (s ⊼ t) = f '' s ⊼ f '' t :=
#print axioms image_infs
  image_image2_distrib <| map_inf f

lemma subset_infs_self : s ⊆ s ⊼ s := fun _a ha ↦ mem_infs.2 ⟨_, ha, _, ha, inf_idem _⟩
#print axioms subset_infs_self
lemma infs_self_subset : s ⊼ s ⊆ s ↔ InfClosed s := infs_subset_iff
#print axioms infs_self_subset

@[simp] lemma infs_self : s ⊼ s = s ↔ InfClosed s :=
  subset_infs_self.le.ge_iff_eq'.symm.trans infs_self_subset

lemma sep_infs_le (s t : Set α) (a : α) :
#print axioms sep_infs_le
    {b ∈ s ⊼ t | a ≤ b} = {b ∈ s | a ≤ b} ⊼ {b ∈ t | a ≤ b} := by ext; aesop

variable (s t u)

theorem iUnion_image_inf_left : ⋃ a ∈ s, (a ⊓ ·) '' t = s ⊼ t :=
#print axioms iUnion_image_inf_left
  iUnion_image_left _

theorem iUnion_image_inf_right : ⋃ b ∈ t, (· ⊓ b) '' s = s ⊼ t :=
#print axioms iUnion_image_inf_right
  iUnion_image_right _

@[simp]
theorem image_inf_prod (s t : Set α) : Set.image2 (fun x x_1 => x ⊓ x_1) s t = s ⊼ t := rfl
#print axioms image_inf_prod

theorem infs_assoc : s ⊼ t ⊼ u = s ⊼ (t ⊼ u) := image2_assoc inf_assoc
#print axioms infs_assoc

theorem infs_comm : s ⊼ t = t ⊼ s := image2_comm inf_comm
#print axioms infs_comm

theorem infs_left_comm : s ⊼ (t ⊼ u) = t ⊼ (s ⊼ u) :=
#print axioms infs_left_comm
  image2_left_comm inf_left_comm

theorem infs_right_comm : s ⊼ t ⊼ u = s ⊼ u ⊼ t :=
#print axioms infs_right_comm
  image2_right_comm inf_right_comm

theorem infs_infs_infs_comm : s ⊼ t ⊼ (u ⊼ v) = s ⊼ u ⊼ (t ⊼ v) :=
#print axioms infs_infs_infs_comm
  image2_image2_image2_comm inf_inf_inf_comm

end Infs

open SetFamily

section DistribLattice

variable [DistribLattice α] (s t u : Set α)

theorem sups_infs_subset_left : s ⊻ t ⊼ u ⊆ (s ⊻ t) ⊼ (s ⊻ u) :=
#print axioms sups_infs_subset_left
  image2_distrib_subset_left sup_inf_left

theorem sups_infs_subset_right : t ⊼ u ⊻ s ⊆ (t ⊻ s) ⊼ (u ⊻ s) :=
#print axioms sups_infs_subset_right
  image2_distrib_subset_right sup_inf_right

theorem infs_sups_subset_left : s ⊼ (t ⊻ u) ⊆ s ⊼ t ⊻ s ⊼ u :=
#print axioms infs_sups_subset_left
  image2_distrib_subset_left inf_sup_left

theorem infs_sups_subset_right : (t ⊻ u) ⊼ s ⊆ t ⊼ s ⊻ u ⊼ s :=
#print axioms infs_sups_subset_right
  image2_distrib_subset_right inf_sup_right

end DistribLattice

end Set

open SetFamily

@[simp]
theorem upperClosure_sups [SemilatticeSup α] (s t : Set α) :
#print axioms upperClosure_sups
    upperClosure (s ⊻ t) = upperClosure s ⊔ upperClosure t := by
  ext a
  simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_sups,
    UpperSet.coe_sup, Set.mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, ha⟩
    exact ⟨⟨b, hb, le_sup_left.trans ha⟩, c, hc, le_sup_right.trans ha⟩
  · rintro ⟨⟨b, hb, hab⟩, c, hc, hac⟩
    exact ⟨_, ⟨b, hb, c, hc, rfl⟩, sup_le hab hac⟩

@[simp]
theorem lowerClosure_infs [SemilatticeInf α] (s t : Set α) :
#print axioms lowerClosure_infs
    lowerClosure (s ⊼ t) = lowerClosure s ⊓ lowerClosure t := by
  ext a
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_infs]
  constructor
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, ha⟩
    exact ⟨⟨b, hb, ha.trans inf_le_left⟩, c, hc, ha.trans inf_le_right⟩
  · rintro ⟨⟨b, hb, hab⟩, c, hc, hac⟩
    exact ⟨_, ⟨b, hb, c, hc, rfl⟩, le_inf hab hac⟩

#print axioms HasSups
#print axioms HasInfs
#print axioms hasSups
#print axioms mem_sups
#print axioms sup_mem_sups
#print axioms sups_subset
#print axioms sups_subset_left
#print axioms sups_subset_right
#print axioms image_subset_sups_left
#print axioms image_subset_sups_right
#print axioms forall_sups_iff
#print axioms sups_subset_iff
#print axioms sups_nonempty
#print axioms Nonempty.sups
#print axioms Nonempty.of_sups_left
#print axioms Nonempty.of_sups_right
#print axioms empty_sups
#print axioms sups_empty
#print axioms sups_eq_empty
#print axioms singleton_sups
#print axioms sups_singleton
#print axioms singleton_sups_singleton
#print axioms sups_union_left
#print axioms sups_union_right
#print axioms sups_inter_subset_left
#print axioms sups_inter_subset_right
#print axioms image_sups
#print axioms subset_sups_self
#print axioms sups_subset_self
#print axioms sep_sups_le
#print axioms iUnion_image_sup_left
#print axioms iUnion_image_sup_right
#print axioms image_sup_prod
#print axioms sups_assoc
#print axioms sups_comm
#print axioms sups_left_comm
#print axioms sups_right_comm
#print axioms sups_sups_sups_comm
#print axioms hasInfs
#print axioms mem_infs
#print axioms inf_mem_infs
#print axioms infs_subset
#print axioms infs_subset_left
#print axioms infs_subset_right
#print axioms image_subset_infs_left
#print axioms image_subset_infs_right
#print axioms forall_infs_iff
#print axioms infs_subset_iff
#print axioms infs_nonempty
#print axioms Nonempty.infs
#print axioms Nonempty.of_infs_left
#print axioms Nonempty.of_infs_right
#print axioms empty_infs
#print axioms infs_empty
#print axioms infs_eq_empty
#print axioms singleton_infs
#print axioms infs_singleton
#print axioms singleton_infs_singleton
#print axioms infs_union_left
#print axioms infs_union_right
#print axioms infs_inter_subset_left
#print axioms infs_inter_subset_right
#print axioms image_infs
#print axioms subset_infs_self
#print axioms infs_self_subset
#print axioms sep_infs_le
#print axioms iUnion_image_inf_left
#print axioms iUnion_image_inf_right
#print axioms image_inf_prod
#print axioms infs_assoc
#print axioms infs_comm
#print axioms infs_left_comm
#print axioms infs_right_comm
#print axioms infs_infs_infs_comm
#print axioms sups_infs_subset_left
#print axioms sups_infs_subset_right
#print axioms infs_sups_subset_left
#print axioms infs_sups_subset_right
#print axioms upperClosure_sups
#print axioms lowerClosure_infs

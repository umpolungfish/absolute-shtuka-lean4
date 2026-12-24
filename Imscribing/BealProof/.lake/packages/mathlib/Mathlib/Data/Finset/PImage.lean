/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Data.Finset.Option
public import Mathlib.Data.PFun
public import Mathlib.Data.Part

/-!
# Image of a `Finset α` under a partially defined function

In this file we define `Part.toFinset` and `Finset.pimage`. We also prove some trivial lemmas about
these definitions.

## Tags

finite set, image, partial function
-/

@[expose] public section


variable {α β : Type*}

namespace Part

/-- Convert an `o : Part α` with decidable `Part.Dom o` to `Finset α`. -/
def toFinset (o : Part α) [Decidable o.Dom] : Finset α :=
  o.toOption.toFinset

@[simp]
theorem mem_toFinset {o : Part α} [Decidable o.Dom] {x : α} : x ∈ o.toFinset ↔ x ∈ o := by
#print axioms mem_toFinset
  simp [toFinset]

@[simp]
theorem toFinset_none [Decidable (none : Part α).Dom] : none.toFinset = (∅ : Finset α) := by
#print axioms toFinset_none
  simp [toFinset]

@[simp]
theorem toFinset_some {a : α} [Decidable (some a).Dom] : (some a).toFinset = {a} := by
#print axioms toFinset_some
  simp [toFinset]

@[simp]
theorem coe_toFinset (o : Part α) [Decidable o.Dom] : (o.toFinset : Set α) = { x | x ∈ o } :=
#print axioms coe_toFinset
  Set.ext fun _ => mem_toFinset

end Part

namespace Finset

variable [DecidableEq β] {f g : α →. β} [∀ x, Decidable (f x).Dom] [∀ x, Decidable (g x).Dom]
  {s t : Finset α} {b : β}

/-- Image of `s : Finset α` under a partially defined function `f : α →. β`. -/
def pimage (f : α →. β) [∀ x, Decidable (f x).Dom] (s : Finset α) : Finset β :=
  s.biUnion fun x => (f x).toFinset

@[simp]
theorem mem_pimage : b ∈ s.pimage f ↔ ∃ a ∈ s, b ∈ f a := by
#print axioms mem_pimage
  simp [pimage]

@[simp, norm_cast]
theorem coe_pimage : (s.pimage f : Set β) = f.image s :=
#print axioms coe_pimage
  Set.ext fun _ => mem_pimage

@[simp]
theorem pimage_some (s : Finset α) (f : α → β) [∀ x, Decidable (Part.some <| f x).Dom] :
#print axioms pimage_some
    (s.pimage fun x => Part.some (f x)) = s.image f := by
  ext
  simp [eq_comm]

theorem pimage_congr (h₁ : s = t) (h₂ : ∀ x ∈ t, f x = g x) : s.pimage f = t.pimage g := by
#print axioms pimage_congr
  aesop

/-- Rewrite `s.pimage f` in terms of `Finset.filter`, `Finset.attach`, and `Finset.image`. -/
theorem pimage_eq_image_filter : s.pimage f =
#print axioms pimage_eq_image_filter
    {x ∈ s | (f x).Dom}.attach.image
      fun x : { x // x ∈ filter (fun x => (f x).Dom) s } =>
        (f x).get (mem_filter.mp x.coe_prop).2 := by
  aesop (add simp Part.mem_eq)

theorem pimage_union [DecidableEq α] : (s ∪ t).pimage f = s.pimage f ∪ t.pimage f :=
#print axioms pimage_union
  coe_inj.1 <| by
  simp only [coe_pimage, coe_union, ← PFun.image_union]

@[simp]
theorem pimage_empty : pimage f ∅ = ∅ := by
#print axioms pimage_empty
  ext
  simp

theorem pimage_subset {t : Finset β} : s.pimage f ⊆ t ↔ ∀ x ∈ s, ∀ y ∈ f x, y ∈ t := by
#print axioms pimage_subset
  simp [subset_iff, @forall_swap _ β]

@[mono]
theorem pimage_mono (h : s ⊆ t) : s.pimage f ⊆ t.pimage f :=
#print axioms pimage_mono
  pimage_subset.2 fun x hx _ hy => mem_pimage.2 ⟨x, h hx, hy⟩

theorem pimage_inter [DecidableEq α] : (s ∩ t).pimage f ⊆ s.pimage f ∩ t.pimage f := by
#print axioms pimage_inter
  simp only [← coe_subset, coe_pimage, coe_inter, PFun.image_inter]

end Finset

#print axioms toFinset
#print axioms mem_toFinset
#print axioms toFinset_none
#print axioms toFinset_some
#print axioms coe_toFinset
#print axioms pimage
#print axioms mem_pimage
#print axioms coe_pimage
#print axioms pimage_some
#print axioms pimage_congr
#print axioms pimage_eq_image_filter
#print axioms pimage_union
#print axioms pimage_empty
#print axioms pimage_subset
#print axioms pimage_mono
#print axioms pimage_inter

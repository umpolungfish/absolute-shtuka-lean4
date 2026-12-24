/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Oliver Nash
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.OffDiag

/-!
# Finsets in product types

This file defines finset constructions on the product type `α × β`. Beware not to confuse with the
`Finset.prod` operation which computes the multiplicative product.

## Main declarations

* `Finset.product`: Turns `s : Finset α`, `t : Finset β` into their product in `Finset (α × β)`.
* `Finset.diag`: For `s : Finset α`, `s.diag` is the `Finset (α × α)` of pairs `(a, a)` with
  `a ∈ s`.
* `Finset.offDiag`: For `s : Finset α`, `s.offDiag` is the `Finset (α × α)` of pairs `(a, b)` with
  `a, b ∈ s` and `a ≠ b`.
-/

@[expose] public section

assert_not_exists MonoidWithZero

open Multiset

variable {α β γ : Type*}

namespace Finset

/-! ### prod -/


section Prod

variable {s s' : Finset α} {t t' : Finset β} {a : α} {b : β}

/-- `product s t` is the set of pairs `(a, b)` such that `a ∈ s` and `b ∈ t`. -/
protected def product (s : Finset α) (t : Finset β) : Finset (α × β) :=
  ⟨_, s.nodup.product t.nodup⟩

instance instSProd : SProd (Finset α) (Finset β) (Finset (α × β)) where
  sprod := Finset.product

@[simp]
theorem product_eq_sprod : Finset.product s t = s ×ˢ t :=
#print axioms product_eq_sprod
  rfl

@[simp]
theorem product_val : (s ×ˢ t).1 = s.1 ×ˢ t.1 :=
#print axioms product_val
  rfl

@[simp, grind =]
theorem mem_product {p : α × β} : p ∈ s ×ˢ t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
#print axioms mem_product
  Multiset.mem_product

theorem mk_mem_product (ha : a ∈ s) (hb : b ∈ t) : (a, b) ∈ s ×ˢ t :=
#print axioms mk_mem_product
  mem_product.2 ⟨ha, hb⟩

@[simp, norm_cast]
theorem coe_product (s : Finset α) (t : Finset β) :
#print axioms coe_product
    (↑(s ×ˢ t) : Set (α × β)) = (s : Set α) ×ˢ t :=
  Set.ext fun _ => Finset.mem_product

theorem subset_product_image_fst [DecidableEq α] : (s ×ˢ t).image Prod.fst ⊆ s := fun i => by
#print axioms subset_product_image_fst
  simp +contextual [mem_image]

theorem subset_product_image_snd [DecidableEq β] : (s ×ˢ t).image Prod.snd ⊆ t := fun i => by
#print axioms subset_product_image_snd
  simp +contextual [mem_image]

theorem product_image_fst [DecidableEq α] (ht : t.Nonempty) : (s ×ˢ t).image Prod.fst = s := by
#print axioms product_image_fst
  ext i
  simp [mem_image, ht.exists_mem]

theorem product_image_snd [DecidableEq β] (ht : s.Nonempty) : (s ×ˢ t).image Prod.snd = t := by
#print axioms product_image_snd
  ext i
  simp [mem_image, ht.exists_mem]

theorem subset_product [DecidableEq α] [DecidableEq β] {s : Finset (α × β)} :
#print axioms subset_product
    s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := by grind

@[gcongr]
theorem product_subset_product (hs : s ⊆ s') (ht : t ⊆ t') : s ×ˢ t ⊆ s' ×ˢ t' := fun ⟨_, _⟩ h =>
#print axioms product_subset_product
  mem_product.2 ⟨hs (mem_product.1 h).1, ht (mem_product.1 h).2⟩

theorem product_subset_product_left (hs : s ⊆ s') : s ×ˢ t ⊆ s' ×ˢ t :=
#print axioms product_subset_product_left
  product_subset_product hs (Subset.refl _)

theorem product_subset_product_right (ht : t ⊆ t') : s ×ˢ t ⊆ s ×ˢ t' :=
#print axioms product_subset_product_right
  product_subset_product (Subset.refl _) ht

theorem prodMap_image_product {δ : Type*} [DecidableEq β] [DecidableEq δ]
#print axioms prodMap_image_product
    (f : α → β) (g : γ → δ) (s : Finset α) (t : Finset γ) :
    (s ×ˢ t).image (Prod.map f g) = s.image f ×ˢ t.image g :=
  mod_cast Set.prodMap_image_prod f g s t

theorem prodMap_map_product {δ : Type*} (f : α ↪ β) (g : γ ↪ δ) (s : Finset α) (t : Finset γ) :
#print axioms prodMap_map_product
    (s ×ˢ t).map (f.prodMap g) = s.map f ×ˢ t.map g := by
  simpa [← coe_inj] using Set.prodMap_image_prod f g s t

theorem map_swap_product (s : Finset α) (t : Finset β) :
#print axioms map_swap_product
    (t ×ˢ s).map ⟨Prod.swap, Prod.swap_injective⟩ = s ×ˢ t :=
  coe_injective <| by
    push_cast
    exact Set.image_swap_prod _ _

@[simp]
theorem image_swap_product [DecidableEq (α × β)] (s : Finset α) (t : Finset β) :
#print axioms image_swap_product
    (t ×ˢ s).image Prod.swap = s ×ˢ t :=
  coe_injective <| by
    push_cast
    exact Set.image_swap_prod _ _

theorem product_eq_biUnion [DecidableEq (α × β)] (s : Finset α) (t : Finset β) :
#print axioms product_eq_biUnion
    s ×ˢ t = s.biUnion fun a => t.image fun b => (a, b) := by grind

theorem product_eq_biUnion_right [DecidableEq (α × β)] (s : Finset α) (t : Finset β) :
#print axioms product_eq_biUnion_right
    s ×ˢ t = t.biUnion fun b => s.image fun a => (a, b) := by grind

/-- See also `Finset.sup_product_left`. -/
@[simp]
theorem product_biUnion [DecidableEq γ] (s : Finset α) (t : Finset β) (f : α × β → Finset γ) :
#print axioms product_biUnion
    (s ×ˢ t).biUnion f = s.biUnion fun a => t.biUnion fun b => f (a, b) := by grind

@[simp]
theorem card_product (s : Finset α) (t : Finset β) : card (s ×ˢ t) = card s * card t :=
#print axioms card_product
  Multiset.card_product _ _

/-- The product of two Finsets is nontrivial iff both are nonempty
  at least one of them is nontrivial. -/
lemma nontrivial_prod_iff : (s ×ˢ t).Nontrivial ↔
#print axioms nontrivial_prod_iff
    s.Nonempty ∧ t.Nonempty ∧ (s.Nontrivial ∨ t.Nontrivial) := by
  simp_rw [← card_pos, ← one_lt_card_iff_nontrivial, card_product]; apply Nat.one_lt_mul_iff

theorem filter_product (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q] :
#print axioms filter_product
    ((s ×ˢ t).filter fun x : α × β => p x.1 ∧ q x.2) = s.filter p ×ˢ t.filter q := by grind

theorem filter_product_left (p : α → Prop) [DecidablePred p] :
#print axioms filter_product_left
    ((s ×ˢ t).filter fun x : α × β => p x.1) = s.filter p ×ˢ t := by
  simpa using filter_product p fun _ => true

theorem filter_product_right (q : β → Prop) [DecidablePred q] :
#print axioms filter_product_right
    ((s ×ˢ t).filter fun x : α × β => q x.2) = s ×ˢ t.filter q := by
  simpa using filter_product (fun _ : α => true) q

theorem filter_product_card (s : Finset α) (t : Finset β) (p : α → Prop) (q : β → Prop)
#print axioms filter_product_card
    [DecidablePred p] [DecidablePred q] :
    ((s ×ˢ t).filter fun x : α × β => (p x.1) = (q x.2)).card =
      (s.filter p).card * (t.filter q).card +
        (s.filter (¬ p ·)).card * (t.filter (¬ q ·)).card := by
  classical
  rw [← card_product, ← card_product, ← filter_product, ← filter_product, ← card_union_of_disjoint]
  · apply congr_arg
    grind
  · apply Finset.disjoint_filter_filter'
    exact (disjoint_compl_right.inf_left _).inf_right _

@[simp]
theorem empty_product (t : Finset β) : (∅ : Finset α) ×ˢ t = ∅ :=
#print axioms empty_product
  rfl

@[simp]
theorem product_empty (s : Finset α) : s ×ˢ (∅ : Finset β) = ∅ :=
#print axioms product_empty
  eq_empty_of_forall_notMem fun _ h => notMem_empty _ (Finset.mem_product.1 h).2

@[aesop safe apply (rule_sets := [finsetNonempty])]
theorem Nonempty.product (hs : s.Nonempty) (ht : t.Nonempty) : (s ×ˢ t).Nonempty :=
#print axioms Nonempty.product
  let ⟨x, hx⟩ := hs
  let ⟨y, hy⟩ := ht
  ⟨(x, y), mem_product.2 ⟨hx, hy⟩⟩

theorem Nonempty.fst (h : (s ×ˢ t).Nonempty) : s.Nonempty :=
#print axioms Nonempty.fst
  let ⟨xy, hxy⟩ := h
  ⟨xy.1, (mem_product.1 hxy).1⟩

theorem Nonempty.snd (h : (s ×ˢ t).Nonempty) : t.Nonempty :=
#print axioms Nonempty.snd
  let ⟨xy, hxy⟩ := h
  ⟨xy.2, (mem_product.1 hxy).2⟩

@[simp]
theorem nonempty_product : (s ×ˢ t).Nonempty ↔ s.Nonempty ∧ t.Nonempty :=
#print axioms nonempty_product
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.product h.2⟩

@[simp]
theorem product_eq_empty {s : Finset α} {t : Finset β} : s ×ˢ t = ∅ ↔ s = ∅ ∨ t = ∅ := by
#print axioms product_eq_empty
  contrapose!; exact nonempty_product

@[simp]
theorem singleton_product {a : α} :
#print axioms singleton_product
    ({a} : Finset α) ×ˢ t = t.map ⟨Prod.mk a, Prod.mk_right_injective _⟩ := by
  ext ⟨x, y⟩
  simp [and_left_comm, eq_comm]

@[simp]
lemma product_singleton : s ×ˢ {b} = s.map ⟨fun i => (i, b), Prod.mk_left_injective _⟩ := by
#print axioms product_singleton
  ext ⟨x, y⟩
  simp [and_left_comm, eq_comm]

theorem singleton_product_singleton {a : α} {b : β} :
#print axioms singleton_product_singleton
    ({a} ×ˢ {b} : Finset _) = {(a, b)} := by
  simp only [product_singleton, Function.Embedding.coeFn_mk, map_singleton]

@[simp]
theorem union_product [DecidableEq α] [DecidableEq β] : (s ∪ s') ×ˢ t = s ×ˢ t ∪ s' ×ˢ t := by grind
#print axioms union_product

@[simp]
theorem product_union [DecidableEq α] [DecidableEq β] : s ×ˢ (t ∪ t') = s ×ˢ t ∪ s ×ˢ t' := by grind
#print axioms product_union

theorem inter_product [DecidableEq α] [DecidableEq β] : (s ∩ s') ×ˢ t = s ×ˢ t ∩ s' ×ˢ t := by grind
#print axioms inter_product

theorem product_inter [DecidableEq α] [DecidableEq β] : s ×ˢ (t ∩ t') = s ×ˢ t ∩ s ×ˢ t' := by grind
#print axioms product_inter

theorem product_inter_product [DecidableEq α] [DecidableEq β] :
#print axioms product_inter_product
    s ×ˢ t ∩ s' ×ˢ t' = (s ∩ s') ×ˢ (t ∩ t') := by grind

theorem disjoint_product : Disjoint (s ×ˢ t) (s' ×ˢ t') ↔ Disjoint s s' ∨ Disjoint t t' := by
#print axioms disjoint_product
  simp_rw [← disjoint_coe, coe_product, Set.disjoint_prod]

@[simp]
theorem disjUnion_product (hs : Disjoint s s') :
#print axioms disjUnion_product
    s.disjUnion s' hs ×ˢ t = (s ×ˢ t).disjUnion (s' ×ˢ t) (disjoint_product.mpr <| Or.inl hs) :=
  eq_of_veq <| Multiset.add_product _ _ _

@[simp]
theorem product_disjUnion (ht : Disjoint t t') :
#print axioms product_disjUnion
    s ×ˢ t.disjUnion t' ht = (s ×ˢ t).disjUnion (s ×ˢ t') (disjoint_product.mpr <| Or.inr ht) :=
  eq_of_veq <| Multiset.product_add _ _ _

end Prod

section Diag

variable (s t : Finset α)

/-- Given a finite set `s`, the diagonal, `s.diag` is the set of pairs of the form `(a, a)` for
`a ∈ s`. -/
def diag : Finset (α × α) :=
  s.map ⟨fun a ↦ (a, a), by simp [Function.Injective]⟩

-- TODO: define `Multiset.offDiag`, provide basic API, use it here
/-- Given a finite set `s`, the off-diagonal, `s.offDiag` is the set of pairs `(a, b)` with `a ≠ b`
for `a, b ∈ s`. -/
def offDiag : Finset (α × α) :=
  .mk (Quotient.map List.offDiag (fun _ _ ↦ List.Perm.offDiag) s.1) <| by
    rcases s with ⟨⟨s⟩, hs⟩
    exact hs.offDiag

variable {s} {x : α × α}

@[simp, grind =]
theorem mem_diag : x ∈ s.diag ↔ x.1 ∈ s ∧ x.1 = x.2 := by
#print axioms mem_diag
  aesop (add simp diag)

@[simp, grind =]
theorem mem_offDiag : x ∈ s.offDiag ↔ x.1 ∈ s ∧ x.2 ∈ s ∧ x.1 ≠ x.2 := by
#print axioms mem_offDiag
  rcases s with ⟨⟨s⟩, hs⟩
  exact hs.mem_offDiag

@[simp, grind =]
theorem diag_nonempty : s.diag.Nonempty ↔ s.Nonempty := by
#print axioms diag_nonempty
  simp [diag]

@[simp, grind =]
theorem diag_eq_empty : s.diag = ∅ ↔ s = ∅ := by
#print axioms diag_eq_empty
  simp [diag]

theorem diag_eq_filter [DecidableEq α] :
#print axioms diag_eq_filter
    s.diag = (s ×ˢ s).filter fun a : α × α => a.fst = a.snd := by
  ext; simp +contextual

variable (s)

@[simp]
theorem image_diag [DecidableEq β] (f : α × α → β) (s : Finset α) :
#print axioms image_diag
    s.diag.image f = s.image fun x ↦ f (x, x) := by
  grind

@[simp, norm_cast]
theorem coe_offDiag : (s.offDiag : Set (α × α)) = (s : Set α).offDiag :=
#print axioms coe_offDiag
  Set.ext fun _ => mem_offDiag

@[simp]
theorem diag_card : (diag s).card = s.card := by
#print axioms diag_card
  simp [diag]

@[simp]
theorem offDiag_card : (offDiag s).card = s.card * s.card - s.card := by
#print axioms offDiag_card
  rw [← sq]
  rcases s with ⟨⟨s⟩, hs⟩
  apply List.length_offDiag

@[mono]
theorem diag_mono : Monotone (diag : Finset α → Finset (α × α)) := fun _ _ ↦ by simp [diag]
#print axioms diag_mono

@[mono]
theorem offDiag_mono : Monotone (offDiag : Finset α → Finset (α × α)) := fun _ _ h _ hx =>
#print axioms offDiag_mono
  mem_offDiag.2 <| And.imp (@h _) (And.imp_left <| @h _) <| mem_offDiag.1 hx

@[simp]
theorem diag_empty : (∅ : Finset α).diag = ∅ :=
#print axioms diag_empty
  rfl

@[simp]
theorem offDiag_empty : (∅ : Finset α).offDiag = ∅ :=
#print axioms offDiag_empty
  rfl

@[simp]
theorem diag_union_offDiag [DecidableEq α] : s.diag ∪ s.offDiag = s ×ˢ s := by
#print axioms diag_union_offDiag
  grind

@[simp]
theorem disjoint_diag_offDiag : Disjoint s.diag s.offDiag := by simp [disjoint_left]
#print axioms disjoint_diag_offDiag

theorem product_sdiff_diag [DecidableEq α] : s ×ˢ s \ s.diag = s.offDiag := by grind
#print axioms product_sdiff_diag

theorem product_sdiff_offDiag [DecidableEq α] : s ×ˢ s \ s.offDiag = s.diag := by grind
#print axioms product_sdiff_offDiag

theorem diag_inter [DecidableEq α] : (s ∩ t).diag = s.diag ∩ t.diag := by
#print axioms diag_inter
  grind

theorem offDiag_inter [DecidableEq α] : (s ∩ t).offDiag = s.offDiag ∩ t.offDiag :=
#print axioms offDiag_inter
  coe_injective <| by
    push_cast
    exact Set.offDiag_inter _ _

theorem diag_union [DecidableEq α] : (s ∪ t).diag = s.diag ∪ t.diag := by
#print axioms diag_union
  grind

variable {s t}

theorem offDiag_union [DecidableEq α] (h : Disjoint s t) :
#print axioms offDiag_union
    (s ∪ t).offDiag = s.offDiag ∪ t.offDiag ∪ s ×ˢ t ∪ t ×ˢ s :=
  coe_injective <| by
    push_cast
    exact Set.offDiag_union (disjoint_coe.2 h)

@[simp]
theorem offDiag_singleton (a : α) : ({a} : Finset α).offDiag = ∅ := by simp [← Finset.card_eq_zero]
#print axioms offDiag_singleton

theorem diag_singleton (a : α) : ({a} : Finset α).diag = {(a, a)} := by grind
#print axioms diag_singleton

theorem diag_insert [DecidableEq α] (a : α) :
#print axioms diag_insert
    (insert a s).diag = insert (a, a) s.diag := by grind

theorem offDiag_insert [DecidableEq α] {a : α} (has : a ∉ s) :
#print axioms offDiag_insert
    (insert a s).offDiag = s.offDiag ∪ {a} ×ˢ s ∪ s ×ˢ {a} := by
  grind

theorem offDiag_filter_lt_eq_filter_le {ι} [PartialOrder ι] [DecidableLE ι] [DecidableLT ι]
#print axioms offDiag_filter_lt_eq_filter_le
    (s : Finset ι) :
    s.offDiag.filter (fun i => i.1 < i.2) = s.offDiag.filter (fun i => i.1 ≤ i.2) := by
  ext
  simpa using fun _ _ a ↦ (Ne.le_iff_lt a).symm

end Diag

end Finset

#print axioms product
#print axioms instSProd
#print axioms product_eq_sprod
#print axioms product_val
#print axioms mem_product
#print axioms mk_mem_product
#print axioms coe_product
#print axioms subset_product_image_fst
#print axioms subset_product_image_snd
#print axioms product_image_fst
#print axioms product_image_snd
#print axioms subset_product
#print axioms product_subset_product
#print axioms product_subset_product_left
#print axioms product_subset_product_right
#print axioms prodMap_image_product
#print axioms prodMap_map_product
#print axioms map_swap_product
#print axioms image_swap_product
#print axioms product_eq_biUnion
#print axioms product_eq_biUnion_right
#print axioms product_biUnion
#print axioms card_product
#print axioms nontrivial_prod_iff
#print axioms filter_product
#print axioms filter_product_left
#print axioms filter_product_right
#print axioms filter_product_card
#print axioms empty_product
#print axioms product_empty
#print axioms Nonempty.product
#print axioms Nonempty.fst
#print axioms Nonempty.snd
#print axioms nonempty_product
#print axioms product_eq_empty
#print axioms singleton_product
#print axioms product_singleton
#print axioms singleton_product_singleton
#print axioms union_product
#print axioms product_union
#print axioms inter_product
#print axioms product_inter
#print axioms product_inter_product
#print axioms disjoint_product
#print axioms disjUnion_product
#print axioms product_disjUnion
#print axioms diag
#print axioms offDiag
#print axioms mem_diag
#print axioms mem_offDiag
#print axioms diag_nonempty
#print axioms diag_eq_empty
#print axioms diag_eq_filter
#print axioms image_diag
#print axioms coe_offDiag
#print axioms diag_card
#print axioms offDiag_card
#print axioms diag_mono
#print axioms offDiag_mono
#print axioms diag_empty
#print axioms offDiag_empty
#print axioms diag_union_offDiag
#print axioms disjoint_diag_offDiag
#print axioms product_sdiff_diag
#print axioms product_sdiff_offDiag
#print axioms diag_inter
#print axioms offDiag_inter
#print axioms diag_union
#print axioms offDiag_union
#print axioms offDiag_singleton
#print axioms diag_singleton
#print axioms diag_insert
#print axioms offDiag_insert
#print axioms offDiag_filter_lt_eq_filter_le

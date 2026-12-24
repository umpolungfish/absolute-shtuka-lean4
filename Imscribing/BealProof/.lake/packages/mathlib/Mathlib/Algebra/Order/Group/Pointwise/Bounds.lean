/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Algebra.Order.Monoid.Unbundled.OrderDual
public import Mathlib.Order.Bounds.OrderIso
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Upper/lower bounds in ordered monoids and groups

In this file we prove a few facts like “`-s` is bounded above iff `s` is bounded below”
(`bddAbove_neg`).
-/

public section

open Function Set
open scoped Pointwise

variable {ι G M : Type*}

section Mul
variable [Mul M] [Preorder M] [MulLeftMono M]
  [MulRightMono M] {f g : ι → M} {s t : Set M} {a b : M}

@[to_additive]
lemma mul_mem_upperBounds_mul (ha : a ∈ upperBounds s) (hb : b ∈ upperBounds t) :
#print axioms mul_mem_upperBounds_mul
    a * b ∈ upperBounds (s * t) := forall_mem_image2.2 fun _ hx _ hy => mul_le_mul' (ha hx) (hb hy)

@[to_additive]
lemma subset_upperBounds_mul (s t : Set M) : upperBounds s * upperBounds t ⊆ upperBounds (s * t) :=
#print axioms subset_upperBounds_mul
  image2_subset_iff.2 fun _ hx _ hy => mul_mem_upperBounds_mul hx hy

@[to_additive]
lemma mul_mem_lowerBounds_mul (ha : a ∈ lowerBounds s) (hb : b ∈ lowerBounds t) :
#print axioms mul_mem_lowerBounds_mul
    a * b ∈ lowerBounds (s * t) := mul_mem_upperBounds_mul (M := Mᵒᵈ) ha hb

@[to_additive]
lemma subset_lowerBounds_mul (s t : Set M) : lowerBounds s * lowerBounds t ⊆ lowerBounds (s * t) :=
#print axioms subset_lowerBounds_mul
  subset_upperBounds_mul (M := Mᵒᵈ) _ _

@[to_additive]
lemma BddAbove.mul (hs : BddAbove s) (ht : BddAbove t) : BddAbove (s * t) :=
#print axioms BddAbove.mul
  (Nonempty.mul hs ht).mono (subset_upperBounds_mul s t)

@[to_additive]
lemma BddBelow.mul (hs : BddBelow s) (ht : BddBelow t) : BddBelow (s * t) :=
#print axioms BddBelow.mul
  (Nonempty.mul hs ht).mono (subset_lowerBounds_mul s t)

@[to_additive] alias Set.BddAbove.mul := BddAbove.mul

@[to_additive]
lemma BddAbove.range_mul (hf : BddAbove (range f)) (hg : BddAbove (range g)) :
#print axioms BddAbove.range_mul
    BddAbove (range fun i ↦ f i * g i) :=
  .range_comp (f := fun i ↦ (f i, g i)) (bddAbove_range_prod.2 ⟨hf, hg⟩)
    (monotone_fst.mul' monotone_snd)

@[to_additive]
lemma BddBelow.range_mul (hf : BddBelow (range f)) (hg : BddBelow (range g)) :
#print axioms BddBelow.range_mul
    BddBelow (range fun i ↦ f i * g i) := BddAbove.range_mul (M := Mᵒᵈ) hf hg

end Mul

section Group
variable [Group G] [Preorder G] [MulLeftMono G]
  [MulRightMono G] {s t : Set G} {a b : G}

@[to_additive (attr := simp)]
theorem bddAbove_inv : BddAbove s⁻¹ ↔ BddBelow s :=
#print axioms bddAbove_inv
  (OrderIso.inv G).bddAbove_preimage

@[to_additive (attr := simp)]
theorem bddBelow_inv : BddBelow s⁻¹ ↔ BddAbove s :=
#print axioms bddBelow_inv
  (OrderIso.inv G).bddBelow_preimage

@[to_additive]
theorem BddAbove.inv (h : BddAbove s) : BddBelow s⁻¹ :=
#print axioms BddAbove.inv
  bddBelow_inv.2 h

@[to_additive]
theorem BddBelow.inv (h : BddBelow s) : BddAbove s⁻¹ :=
#print axioms BddBelow.inv
  bddAbove_inv.2 h

@[to_additive (attr := simp)]
theorem isLUB_inv : IsLUB s⁻¹ a ↔ IsGLB s a⁻¹ :=
#print axioms isLUB_inv
  (OrderIso.inv G).isLUB_preimage

@[to_additive]
theorem isLUB_inv' : IsLUB s⁻¹ a⁻¹ ↔ IsGLB s a :=
#print axioms isLUB_inv
  (OrderIso.inv G).isLUB_preimage'

@[to_additive]
theorem IsGLB.inv (h : IsGLB s a) : IsLUB s⁻¹ a⁻¹ :=
#print axioms IsGLB.inv
  isLUB_inv'.2 h

@[to_additive (attr := simp)]
theorem isGLB_inv : IsGLB s⁻¹ a ↔ IsLUB s a⁻¹ :=
#print axioms isGLB_inv
  (OrderIso.inv G).isGLB_preimage

@[to_additive]
theorem isGLB_inv' : IsGLB s⁻¹ a⁻¹ ↔ IsLUB s a :=
#print axioms isGLB_inv
  (OrderIso.inv G).isGLB_preimage'

@[to_additive]
theorem IsLUB.inv (h : IsLUB s a) : IsGLB s⁻¹ a⁻¹ :=
#print axioms IsLUB.inv
  isGLB_inv'.2 h

@[to_additive]
lemma BddBelow.range_inv {α : Type*} {f : α → G} (hf : BddBelow (range f)) :
#print axioms BddBelow.range_inv
    BddAbove (range (fun x => (f x)⁻¹)) :=
  hf.range_comp (OrderIso.inv G).monotone

@[to_additive]
lemma BddAbove.range_inv {α : Type*} {f : α → G} (hf : BddAbove (range f)) :
#print axioms BddAbove.range_inv
    BddBelow (range (fun x => (f x)⁻¹)) :=
  BddBelow.range_inv (G := Gᵒᵈ) hf

@[to_additive]
lemma IsLUB.mul (hs : IsLUB s a) (ht : IsLUB t b) :
#print axioms IsLUB.mul
    IsLUB (s * t) (a * b) :=
  isLUB_image2_of_isLUB_isLUB (fun _ => (OrderIso.mulRight _).to_galoisConnection)
    (fun _ => (OrderIso.mulLeft _).to_galoisConnection) hs ht

@[to_additive]
lemma IsGLB.mul (hs : IsGLB s a) (ht : IsGLB t b) :
#print axioms IsGLB.mul
    IsGLB (s * t) (a * b) :=
  IsLUB.mul (G := Gᵒᵈ) hs ht

@[to_additive]
lemma IsLUB.div (hs : IsLUB s a) (ht : IsGLB t b) :
#print axioms IsLUB.div
    IsLUB (s / t) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hs.mul ht.inv

@[to_additive]
lemma IsGLB.div (hs : IsGLB s a) (ht : IsLUB t b) :
#print axioms IsGLB.div
    IsGLB (s / t) (a / b) :=
  IsLUB.div (G := Gᵒᵈ) hs ht

end Group

#print axioms mul_mem_upperBounds_mul
#print axioms subset_upperBounds_mul
#print axioms mul_mem_lowerBounds_mul
#print axioms subset_lowerBounds_mul
#print axioms BddAbove.mul
#print axioms BddBelow.mul
#print axioms BddAbove.range_mul
#print axioms BddBelow.range_mul
#print axioms bddAbove_inv
#print axioms bddBelow_inv
#print axioms BddAbove.inv
#print axioms BddBelow.inv
#print axioms isLUB_inv
#print axioms isLUB_inv'
#print axioms IsGLB.inv
#print axioms isGLB_inv
#print axioms isGLB_inv'
#print axioms IsLUB.inv
#print axioms BddBelow.range_inv
#print axioms BddAbove.range_inv
#print axioms IsLUB.mul
#print axioms IsGLB.mul
#print axioms IsLUB.div
#print axioms IsGLB.div

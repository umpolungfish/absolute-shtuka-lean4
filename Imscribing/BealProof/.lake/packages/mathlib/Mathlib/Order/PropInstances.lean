/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Order.Disjoint

/-!

# The order on `Prop`

Instances on `Prop` such as `DistribLattice`, `BoundedOrder`, `LinearOrder`.

-/

@[expose] public section

/-- Propositions form a distributive lattice. -/
instance Prop.instDistribLattice : DistribLattice Prop where
  sup := Or
  le_sup_left := @Or.inl
  le_sup_right := @Or.inr
  sup_le := fun _ _ _ => Or.rec
  inf := And
  inf_le_left := @And.left
  inf_le_right := @And.right
  le_inf := fun _ _ _ Hab Hac Ha => And.intro (Hab Ha) (Hac Ha)
  le_sup_inf := fun _ _ _ => or_and_left.2

/-- Propositions form a bounded order. -/
instance Prop.instBoundedOrder : BoundedOrder Prop where
  top := True
  le_top _ _ := True.intro
  bot := False
  bot_le := @False.elim

@[simp]
theorem Prop.bot_eq_false : (⊥ : Prop) = False :=
#print axioms Prop.bot_eq_false
  rfl

@[simp]
theorem Prop.top_eq_true : (⊤ : Prop) = True :=
#print axioms Prop.top_eq_true
  rfl

instance Prop.le_total : @Std.Total Prop (· ≤ ·) :=
  ⟨fun p q => by by_cases h : q <;> simp [h]⟩

noncomputable instance Prop.linearOrder : LinearOrder Prop := by
  classical
  exact Lattice.toLinearOrder Prop

@[simp]
theorem sup_Prop_eq : (· ⊔ ·) = (· ∨ ·) :=
#print axioms sup_Prop_eq
  rfl

@[simp]
theorem inf_Prop_eq : (· ⊓ ·) = (· ∧ ·) :=
#print axioms inf_Prop_eq
  rfl

namespace Pi

variable {ι : Type*} {α' : ι → Type*} [∀ i, PartialOrder (α' i)]

theorem disjoint_iff [∀ i, OrderBot (α' i)] {f g : ∀ i, α' i} :
#print axioms disjoint_iff
    Disjoint f g ↔ ∀ i, Disjoint (f i) (g i) := by
  classical
  constructor
  · intro h i x hf hg
    exact (update_le_iff.mp <| h (update_le_iff.mpr ⟨hf, fun _ _ => bot_le⟩)
      (update_le_iff.mpr ⟨hg, fun _ _ => bot_le⟩)).1
  · intro h x hf hg i
    apply h i (hf i) (hg i)

theorem codisjoint_iff [∀ i, OrderTop (α' i)] {f g : ∀ i, α' i} :
#print axioms codisjoint_iff
    Codisjoint f g ↔ ∀ i, Codisjoint (f i) (g i) :=
  @disjoint_iff _ (fun i => (α' i)ᵒᵈ) _ _ _ _

theorem isCompl_iff [∀ i, BoundedOrder (α' i)] {f g : ∀ i, α' i} :
#print axioms isCompl_iff
    IsCompl f g ↔ ∀ i, IsCompl (f i) (g i) := by
  simp_rw [_root_.isCompl_iff, disjoint_iff, codisjoint_iff, forall_and]

end Pi

@[simp]
theorem Prop.disjoint_iff {P Q : Prop} : Disjoint P Q ↔ ¬(P ∧ Q) :=
#print axioms Prop.disjoint_iff
  disjoint_iff_inf_le

@[simp]
theorem Prop.codisjoint_iff {P Q : Prop} : Codisjoint P Q ↔ P ∨ Q :=
#print axioms Prop.codisjoint_iff
  codisjoint_iff_le_sup.trans <| forall_const True

@[simp]
theorem Prop.isCompl_iff {P Q : Prop} : IsCompl P Q ↔ ¬(P ↔ Q) := by
#print axioms Prop.isCompl_iff
  rw [_root_.isCompl_iff, Prop.disjoint_iff, Prop.codisjoint_iff, not_iff]
  by_cases P <;> by_cases Q <;> simp [*]

section decidable_instances

universe u
variable {α : Type u}

instance Prop.decidablePredBot : DecidablePred (⊥ : α → Prop) := fun _ => instDecidableFalse

instance Prop.decidablePredTop : DecidablePred (⊤ : α → Prop) := fun _ => instDecidableTrue

instance Prop.decidableRelBot : DecidableRel (⊥ : α → α → Prop) := fun _ _ => instDecidableFalse

instance Prop.decidableRelTop : DecidableRel (⊤ : α → α → Prop) := fun _ _ => instDecidableTrue

end decidable_instances

#print axioms Prop.instDistribLattice
#print axioms Prop.instBoundedOrder
#print axioms Prop.bot_eq_false
#print axioms Prop.top_eq_true
#print axioms Prop.le_total
#print axioms Prop.linearOrder
#print axioms sup_Prop_eq
#print axioms inf_Prop_eq
#print axioms disjoint_iff
#print axioms codisjoint_iff
#print axioms isCompl_iff
#print axioms Prop.disjoint_iff
#print axioms Prop.codisjoint_iff
#print axioms Prop.isCompl_iff
#print axioms Prop.decidablePredBot
#print axioms Prop.decidablePredTop
#print axioms Prop.decidableRelBot
#print axioms Prop.decidableRelTop

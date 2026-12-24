/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Tauto

/-!
# Turning a preorder into a partial order

This file allows to make a preorder into a partial order by quotienting out the elements `a`, `b`
such that `a ≤ b` and `b ≤ a`.

`Antisymmetrization` is a functor from `Preorder` to `PartialOrder`. See `Preorder_to_PartialOrder`.

## Main declarations

* `AntisymmRel`: The antisymmetrization relation. `AntisymmRel r a b` means that `a` and `b` are
  related both ways by `r`.
* `Antisymmetrization α r`: The quotient of `α` by `AntisymmRel r`. Even when `r` is just a
  preorder, `Antisymmetrization α` is a partial order.
-/

@[expose] public section

open Function OrderDual

variable {α β : Type*} {a b c d : α}

section Relation

variable (r : α → α → Prop)

/-- The antisymmetrization relation `AntisymmRel r` is defined so that
`AntisymmRel r a b ↔ r a b ∧ r b a`. -/
def AntisymmRel (a b : α) : Prop :=
  r a b ∧ r b a

theorem antisymmRel_swap : AntisymmRel (swap r) = AntisymmRel r :=
#print axioms antisymmRel_swap
  funext₂ fun _ _ ↦ propext and_comm

theorem antisymmRel_swap_apply : AntisymmRel (swap r) a b ↔ AntisymmRel r a b :=
#print axioms antisymmRel_swap_apply
  and_comm

@[simp, refl]
theorem AntisymmRel.refl [Std.Refl r] (a : α) : AntisymmRel r a a :=
#print axioms AntisymmRel.refl
  ⟨_root_.refl _, _root_.refl _⟩

variable {r} in
lemma AntisymmRel.rfl [Std.Refl r] {a : α} : AntisymmRel r a a := .refl ..
#print axioms AntisymmRel.rfl

instance [Std.Refl r] : Std.Refl (AntisymmRel r) where
  refl := .refl r

variable {r}

theorem AntisymmRel.of_eq [Std.Refl r] {a b : α} (h : a = b) : AntisymmRel r a b := h ▸ .rfl
#print axioms AntisymmRel.of_eq
alias Eq.antisymmRel := AntisymmRel.of_eq

@[symm]
theorem AntisymmRel.symm : AntisymmRel r a b → AntisymmRel r b a :=
#print axioms AntisymmRel.symm
  And.symm

instance : Std.Symm (AntisymmRel r) where
  symm _ _ := AntisymmRel.symm

theorem antisymmRel_comm : AntisymmRel r a b ↔ AntisymmRel r b a :=
#print axioms antisymmRel_comm
  And.comm

@[trans]
theorem AntisymmRel.trans [IsTrans α r] (hab : AntisymmRel r a b) (hbc : AntisymmRel r b c) :
#print axioms AntisymmRel.trans
    AntisymmRel r a c :=
  ⟨_root_.trans hab.1 hbc.1, _root_.trans hbc.2 hab.2⟩

instance [IsTrans α r] : IsTrans α (AntisymmRel r) where
  trans _ _ _ := .trans

instance AntisymmRel.decidableRel [DecidableRel r] : DecidableRel (AntisymmRel r) :=
  fun _ _ ↦ instDecidableAnd

@[simp]
theorem antisymmRel_iff_eq [Std.Refl r] [Std.Antisymm r] : AntisymmRel r a b ↔ a = b :=
#print axioms antisymmRel_iff_eq
  antisymm_iff

alias ⟨AntisymmRel.eq, _⟩ := antisymmRel_iff_eq

namespace Mathlib.Tactic.GCongr

variable {α : Type*} {a b : α} {r : α → α → Prop}

lemma AntisymmRel.left (h : AntisymmRel r a b) : r a b := h.1
#print axioms AntisymmRel.left
lemma AntisymmRel.right (h : AntisymmRel r a b) : r b a := h.2
#print axioms AntisymmRel.right

/-- See if the term is `AntisymmRel r a b` and the goal is `r a b`. -/
@[gcongr_forward] meta def exactAntisymmRelLeft : ForwardExt where
  eval h goal := do goal.assignIfDefEq (← Lean.Meta.mkAppM ``AntisymmRel.left #[h])

/-- See if the term is `AntisymmRel r a b` and the goal is `r b a`. -/
@[gcongr_forward] meta def exactAntisymmRelRight : ForwardExt where
  eval h goal := do goal.assignIfDefEq (← Lean.Meta.mkAppM ``AntisymmRel.right #[h])

end Mathlib.Tactic.GCongr

end Relation

section LE

variable [LE α]

theorem AntisymmRel.le (h : AntisymmRel (· ≤ ·) a b) : a ≤ b := h.1
#print axioms AntisymmRel.le
theorem AntisymmRel.ge (h : AntisymmRel (· ≤ ·) a b) : b ≤ a := h.2
#print axioms AntisymmRel.ge

end LE

section IsPreorder

variable (α) (r : α → α → Prop) [IsPreorder α r]

/-- The antisymmetrization relation as an equivalence relation. -/
@[simps]
def AntisymmRel.setoid : Setoid α :=
  ⟨AntisymmRel r, .refl r, .symm, .trans⟩

/-- The partial order derived from a preorder by making pairwise comparable elements equal. This is
the quotient by `fun a b => a ≤ b ∧ b ≤ a`. -/
def Antisymmetrization : Type _ :=
  Quotient <| AntisymmRel.setoid α r

variable {α}

/-- Turn an element into its antisymmetrization. -/
def toAntisymmetrization : α → Antisymmetrization α r :=
  Quotient.mk _

/-- Get a representative from the antisymmetrization. -/
noncomputable def ofAntisymmetrization : Antisymmetrization α r → α :=
  Quotient.out

instance [Inhabited α] : Inhabited (Antisymmetrization α r) := by
  unfold Antisymmetrization; infer_instance

instance [Subsingleton α] : Subsingleton (Antisymmetrization α r) := by
  unfold Antisymmetrization; infer_instance

@[elab_as_elim]
protected theorem Antisymmetrization.ind {p : Antisymmetrization α r → Prop} :
#print axioms Antisymmetrization.ind
    (∀ a, p <| toAntisymmetrization r a) → ∀ q, p q :=
  Quot.ind

@[elab_as_elim]
protected theorem Antisymmetrization.induction_on {p : Antisymmetrization α r → Prop}
#print axioms Antisymmetrization.induction_on
    (a : Antisymmetrization α r) (h : ∀ a, p <| toAntisymmetrization r a) : p a :=
  Quotient.inductionOn' a h

@[simp]
theorem toAntisymmetrization_ofAntisymmetrization (a : Antisymmetrization α r) :
#print axioms toAntisymmetrization_ofAntisymmetrization
    toAntisymmetrization r (ofAntisymmetrization r a) = a :=
  Quotient.out_eq' _

end IsPreorder

section Preorder

variable [Preorder α] [Preorder β]

theorem le_iff_lt_or_antisymmRel : a ≤ b ↔ a < b ∨ AntisymmRel (· ≤ ·) a b := by
#print axioms le_iff_lt_or_antisymmRel
  rw [lt_iff_le_not_ge, AntisymmRel]
  tauto

alias ⟨LE.le.lt_or_antisymmRel, _⟩ := le_iff_lt_or_antisymmRel

theorem le_of_le_of_antisymmRel (h₁ : a ≤ b) (h₂ : AntisymmRel (· ≤ ·) b c) : a ≤ c :=
#print axioms le_of_le_of_antisymmRel
  h₁.trans h₂.le

theorem le_of_antisymmRel_of_le (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : b ≤ c) : a ≤ c :=
#print axioms le_of_antisymmRel_of_le
  h₁.le.trans h₂

alias LE.le.trans_antisymmRel := le_of_le_of_antisymmRel
alias AntisymmRel.trans_le := le_of_antisymmRel_of_le

theorem lt_of_lt_of_antisymmRel (h₁ : a < b) (h₂ : AntisymmRel (· ≤ ·) b c) : a < c :=
#print axioms lt_of_lt_of_antisymmRel
  h₁.trans_le h₂.le

theorem lt_of_antisymmRel_of_lt (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : b < c) : a < c :=
#print axioms lt_of_antisymmRel_of_lt
  h₁.le.trans_lt h₂

alias LT.lt.trans_antisymmRel := lt_of_lt_of_antisymmRel
alias AntisymmRel.trans_lt := lt_of_antisymmRel_of_lt

theorem not_lt_of_antisymmRel (h : AntisymmRel (· ≤ ·) a b) : ¬ a < b :=
#print axioms not_lt_of_antisymmRel
  h.ge.not_gt

theorem not_gt_of_antisymmRel (h : AntisymmRel (· ≤ ·) a b) : ¬ b < a :=
#print axioms not_gt_of_antisymmRel
  h.le.not_gt

alias AntisymmRel.not_lt := not_lt_of_antisymmRel
alias AntisymmRel.not_gt := not_gt_of_antisymmRel

theorem not_antisymmRel_of_lt : a < b → ¬ AntisymmRel (· ≤ ·) a b :=
#print axioms not_antisymmRel_of_lt
  imp_not_comm.1 not_lt_of_antisymmRel

theorem not_antisymmRel_of_gt : b < a → ¬ AntisymmRel (· ≤ ·) a b :=
#print axioms not_antisymmRel_of_gt
  imp_not_comm.1 not_gt_of_antisymmRel

alias LT.lt.not_antisymmRel := not_antisymmRel_of_lt
alias LT.lt.not_antisymmRel_symm := not_antisymmRel_of_gt

instance : @Trans α α α (· ≤ ·) (AntisymmRel (· ≤ ·)) (· ≤ ·) where
  trans := le_of_le_of_antisymmRel

instance : @Trans α α α (AntisymmRel (· ≤ ·)) (· ≤ ·) (· ≤ ·) where
  trans := le_of_antisymmRel_of_le

instance : @Trans α α α (· < ·) (AntisymmRel (· ≤ ·)) (· < ·) where
  trans := lt_of_lt_of_antisymmRel

instance : @Trans α α α (AntisymmRel (· ≤ ·)) (· < ·) (· < ·) where
  trans := lt_of_antisymmRel_of_lt

theorem AntisymmRel.le_congr (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : AntisymmRel (· ≤ ·) c d) :
#print axioms AntisymmRel.le_congr
    a ≤ c ↔ b ≤ d where
  mp h := (h₁.symm.trans_le h).trans_antisymmRel h₂
  mpr h := (h₁.trans_le h).trans_antisymmRel h₂.symm

theorem AntisymmRel.le_congr_left (h : AntisymmRel (· ≤ ·) a b) : a ≤ c ↔ b ≤ c :=
#print axioms AntisymmRel.le_congr_left
  h.le_congr .rfl

theorem AntisymmRel.le_congr_right (h : AntisymmRel (· ≤ ·) b c) : a ≤ b ↔ a ≤ c :=
#print axioms AntisymmRel.le_congr_right
  AntisymmRel.rfl.le_congr h

theorem AntisymmRel.lt_congr (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : AntisymmRel (· ≤ ·) c d) :
#print axioms AntisymmRel.lt_congr
    a < c ↔ b < d where
  mp h := (h₁.symm.trans_lt h).trans_antisymmRel h₂
  mpr h := (h₁.trans_lt h).trans_antisymmRel h₂.symm

theorem AntisymmRel.lt_congr_left (h : AntisymmRel (· ≤ ·) a b) : a < c ↔ b < c :=
#print axioms AntisymmRel.lt_congr_left
  h.lt_congr .rfl

theorem AntisymmRel.lt_congr_right (h : AntisymmRel (· ≤ ·) b c) : a < b ↔ a < c :=
#print axioms AntisymmRel.lt_congr_right
  AntisymmRel.rfl.lt_congr h

theorem AntisymmRel.antisymmRel_congr
#print axioms AntisymmRel.antisymmRel_congr
    (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : AntisymmRel (· ≤ ·) c d) :
    AntisymmRel (· ≤ ·) a c ↔ AntisymmRel (· ≤ ·) b d :=
  rel_congr h₁ h₂

theorem AntisymmRel.antisymmRel_congr_left (h : AntisymmRel (· ≤ ·) a b) :
#print axioms AntisymmRel.antisymmRel_congr_left
    AntisymmRel (· ≤ ·) a c ↔ AntisymmRel (· ≤ ·) b c :=
  rel_congr_left h

theorem AntisymmRel.antisymmRel_congr_right (h : AntisymmRel (· ≤ ·) b c) :
#print axioms AntisymmRel.antisymmRel_congr_right
    AntisymmRel (· ≤ ·) a b ↔ AntisymmRel (· ≤ ·) a c :=
  rel_congr_right h

theorem AntisymmRel.image (h : AntisymmRel (· ≤ ·) a b) {f : α → β} (hf : Monotone f) :
#print axioms AntisymmRel.image
    AntisymmRel (· ≤ ·) (f a) (f b) :=
  ⟨hf h.1, hf h.2⟩

instance instPartialOrderAntisymmetrization : PartialOrder (Antisymmetrization α (· ≤ ·)) where
  le :=
    Quotient.lift₂ (· ≤ ·) fun (_ _ _ _ : α) h₁ h₂ =>
      propext ⟨fun h => h₁.2.trans <| h.trans h₂.1, fun h => h₁.1.trans <| h.trans h₂.2⟩
  lt :=
    Quotient.lift₂ (· < ·) fun (_ _ _ _ : α) h₁ h₂ =>
      propext ⟨fun h => h₁.2.trans_lt <| h.trans_le h₂.1, fun h =>
                h₁.1.trans_lt <| h.trans_le h₂.2⟩
  le_refl a := Quotient.inductionOn' a le_refl
  le_trans a b c := Quotient.inductionOn₃' a b c fun _ _ _ => le_trans
  lt_iff_le_not_ge a b := Quotient.inductionOn₂' a b fun _ _ => lt_iff_le_not_ge
  le_antisymm a b := Quotient.inductionOn₂' a b fun _ _ hab hba => Quotient.sound' ⟨hab, hba⟩

theorem antisymmetrization_fibration :
#print axioms antisymmetrization_fibration
    Relation.Fibration (· < ·) (· < ·) (toAntisymmetrization (α := α) (· ≤ ·)) := by
  rintro a ⟨b⟩ h
  exact ⟨b, h, rfl⟩

theorem acc_antisymmetrization_iff : Acc (· < ·)
#print axioms acc_antisymmetrization_iff
    (toAntisymmetrization (α := α) (· ≤ ·) a) ↔ Acc (· < ·) a :=
  acc_lift₂_iff

theorem wellFounded_antisymmetrization_iff :
#print axioms wellFounded_antisymmetrization_iff
    WellFounded (@LT.lt (Antisymmetrization α (· ≤ ·)) _) ↔ WellFounded (@LT.lt α _) :=
  wellFounded_lift₂_iff

theorem wellFoundedLT_antisymmetrization_iff :
#print axioms wellFoundedLT_antisymmetrization_iff
    WellFoundedLT (Antisymmetrization α (· ≤ ·)) ↔ WellFoundedLT α := by
  simp_rw [isWellFounded_iff, wellFounded_antisymmetrization_iff]

theorem wellFoundedGT_antisymmetrization_iff :
#print axioms wellFoundedGT_antisymmetrization_iff
    WellFoundedGT (Antisymmetrization α (· ≤ ·)) ↔ WellFoundedGT α := by
  simp_rw [isWellFounded_iff]
  convert wellFounded_liftOn₂'_iff with ⟨_⟩ ⟨_⟩
  exact fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h ↦ (h₂.2.trans_lt h).trans_le h₁.1, fun h ↦ (h₂.1.trans_lt h).trans_le h₁.2⟩

instance [WellFoundedLT α] : WellFoundedLT (Antisymmetrization α (· ≤ ·)) :=
  wellFoundedLT_antisymmetrization_iff.mpr ‹_›

instance [WellFoundedGT α] : WellFoundedGT (Antisymmetrization α (· ≤ ·)) :=
  wellFoundedGT_antisymmetrization_iff.mpr ‹_›

instance [DecidableLE α] [DecidableLT α] [@Std.Total α (· ≤ ·)] :
    LinearOrder (Antisymmetrization α (· ≤ ·)) :=
  { instPartialOrderAntisymmetrization with
    le_total := fun a b => Quotient.inductionOn₂' a b <| total_of (· ≤ ·),
    toDecidableLE := fun _ _ => show Decidable (Quotient.liftOn₂' _ _ _ _) from inferInstance,
    toDecidableLT := fun _ _ => show Decidable (Quotient.liftOn₂' _ _ _ _) from inferInstance }

@[simp]
theorem toAntisymmetrization_le_toAntisymmetrization_iff :
#print axioms toAntisymmetrization_le_toAntisymmetrization_iff
    toAntisymmetrization (α := α) (· ≤ ·) a ≤ toAntisymmetrization (α := α) (· ≤ ·) b ↔ a ≤ b :=
  Iff.rfl

@[simp]
theorem toAntisymmetrization_lt_toAntisymmetrization_iff :
#print axioms toAntisymmetrization_lt_toAntisymmetrization_iff
    toAntisymmetrization (α := α) (· ≤ ·) a < toAntisymmetrization (α := α) (· ≤ ·) b ↔ a < b :=
  Iff.rfl

@[simp]
theorem ofAntisymmetrization_le_ofAntisymmetrization_iff {a b : Antisymmetrization α (· ≤ ·)} :
#print axioms ofAntisymmetrization_le_ofAntisymmetrization_iff
    ofAntisymmetrization (· ≤ ·) a ≤ ofAntisymmetrization (· ≤ ·) b ↔ a ≤ b :=
  (Quotient.outRelEmbedding _).map_rel_iff

@[simp]
theorem ofAntisymmetrization_lt_ofAntisymmetrization_iff {a b : Antisymmetrization α (· ≤ ·)} :
#print axioms ofAntisymmetrization_lt_ofAntisymmetrization_iff
    ofAntisymmetrization (· ≤ ·) a < ofAntisymmetrization (· ≤ ·) b ↔ a < b :=
  (Quotient.outRelEmbedding _).map_rel_iff

@[mono]
theorem toAntisymmetrization_mono : Monotone (toAntisymmetrization (α := α) (· ≤ ·)) :=
#print axioms toAntisymmetrization_mono
  fun _ _ => id

set_option backward.privateInPublic true in
open scoped Relator in
private theorem liftFun_antisymmRel (f : α →o β) :
#print axioms liftFun_antisymmRel
    ((AntisymmRel.setoid α (· ≤ ·)).r ⇒ (AntisymmRel.setoid β (· ≤ ·)).r) f f := fun _ _ h =>
  ⟨f.mono h.1, f.mono h.2⟩

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Turns an order homomorphism from `α` to `β` into one from `Antisymmetrization α` to
`Antisymmetrization β`. `Antisymmetrization` is actually a functor. See `Preorder_to_PartialOrder`.
-/
protected def OrderHom.antisymmetrization (f : α →o β) :
    Antisymmetrization α (· ≤ ·) →o Antisymmetrization β (· ≤ ·) :=
  ⟨Quotient.map' f <| liftFun_antisymmRel f, fun a b => Quotient.inductionOn₂' a b <| f.mono⟩

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[simp]
theorem OrderHom.coe_antisymmetrization (f : α →o β) :
#print axioms OrderHom.coe_antisymmetrization
    ⇑f.antisymmetrization = Quotient.map' f (liftFun_antisymmRel f) :=
  rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
theorem OrderHom.antisymmetrization_apply (f : α →o β) (a : Antisymmetrization α (· ≤ ·)) :
#print axioms OrderHom.antisymmetrization_apply
    f.antisymmetrization a = Quotient.map' f (liftFun_antisymmRel f) a :=
  rfl

@[simp]
theorem OrderHom.antisymmetrization_apply_mk (f : α →o β) (a : α) :
#print axioms OrderHom.antisymmetrization_apply_mk
    f.antisymmetrization (toAntisymmetrization _ a) = toAntisymmetrization _ (f a) :=
  @Quotient.map_mk _ _ (_root_.id _) (_root_.id _) f (liftFun_antisymmRel f) _

variable (α)

/-- `ofAntisymmetrization` as an order embedding. -/
@[simps]
noncomputable def OrderEmbedding.ofAntisymmetrization : Antisymmetrization α (· ≤ ·) ↪o α :=
  { Quotient.outRelEmbedding _ with toFun := _root_.ofAntisymmetrization _ }

/-- `Antisymmetrization` and `orderDual` commute. -/
def OrderIso.dualAntisymmetrization :
    (Antisymmetrization α (· ≤ ·))ᵒᵈ ≃o Antisymmetrization αᵒᵈ (· ≤ ·) where
  toFun := (Quotient.map' id) fun _ _ => And.symm
  invFun := (Quotient.map' id) fun _ _ => And.symm
  left_inv a := Quotient.inductionOn' a fun a => by simp_rw [Quotient.map'_mk'', id]
  right_inv a := Quotient.inductionOn' a fun a => by simp_rw [Quotient.map'_mk'', id]
  map_rel_iff' := @fun a b => Quotient.inductionOn₂' a b fun _ _ => Iff.rfl

@[simp]
theorem OrderIso.dualAntisymmetrization_apply (a : α) :
#print axioms OrderIso.dualAntisymmetrization_apply
    OrderIso.dualAntisymmetrization _ (toDual <| toAntisymmetrization _ a) =
      toAntisymmetrization _ (toDual a) :=
  rfl

@[simp]
theorem OrderIso.dualAntisymmetrization_symm_apply (a : α) :
#print axioms OrderIso.dualAntisymmetrization_symm_apply
    (OrderIso.dualAntisymmetrization _).symm (toAntisymmetrization _ <| toDual a) =
      toDual (toAntisymmetrization _ a) :=
  rfl

end Preorder

section SymmGen

open Relation

variable {r : α → α → Prop}

theorem AntisymmRel.symmGen (h : AntisymmRel r a b) : SymmGen r a b :=
#print axioms AntisymmRel.symmGen
  Or.inl h.1

variable [Preorder α]

theorem Relation.SymmGen.of_lt (h : a < b) : SymmGen (· ≤ ·) a b := h.le.symmGen
#print axioms Relation.SymmGen.of_lt
theorem Relation.SymmGen.of_gt (h : b < a) : SymmGen (· ≤ ·) a b := h.le.symmGen_symm
#print axioms Relation.SymmGen.of_gt

alias _root_.LT.lt.symmGen := SymmGen.of_lt
alias _root_.LT.lt.symmGen_symm := SymmGen.of_gt

@[trans]
theorem Relation.SymmGen.of_symmGen_of_antisymmRel
#print axioms Relation.SymmGen.of_symmGen_of_antisymmRel
    (h₁ : SymmGen (· ≤ ·) a b) (h₂ : AntisymmRel (· ≤ ·) b c) : SymmGen (· ≤ ·) a c := by
  obtain (h | h) := h₁
  · exact (h.trans h₂.le).symmGen
  · exact (h₂.ge.trans h).symmGen_symm

alias Relation.SymmGen.trans_antisymmRel := SymmGen.of_symmGen_of_antisymmRel

instance : @Trans α α α (SymmGen (· ≤ ·)) (AntisymmRel (· ≤ ·)) (SymmGen (· ≤ ·)) where
  trans := SymmGen.of_symmGen_of_antisymmRel

@[trans]
theorem Relation.SymmGen.of_antisymmRel_of_symmGen
#print axioms Relation.SymmGen.of_antisymmRel_of_symmGen
    (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : SymmGen (· ≤ ·) b c) : SymmGen (· ≤ ·) a c :=
  (h₂.symm.trans_antisymmRel h₁.symm).symm

alias AntisymmRel.trans_symmGen := SymmGen.of_antisymmRel_of_symmGen

instance : @Trans α α α (AntisymmRel (· ≤ ·)) (SymmGen (· ≤ ·)) (SymmGen (· ≤ ·)) where
  trans := SymmGen.of_antisymmRel_of_symmGen

theorem AntisymmRel.symmGen_congr (h₁ : AntisymmRel (· ≤ ·) a b) (h₂ : AntisymmRel (· ≤ ·) c d) :
#print axioms AntisymmRel.symmGen_congr
    SymmGen (· ≤ ·) a c ↔ SymmGen (· ≤ ·) b d where
  mp h := (h₁.symm.trans_symmGen h).trans_antisymmRel h₂
  mpr h := (h₁.trans_symmGen h).trans_antisymmRel h₂.symm

theorem AntisymmRel.symmGen_congr_left (h : AntisymmRel (· ≤ ·) a b) :
#print axioms AntisymmRel.symmGen_congr_left
    SymmGen (· ≤ ·) a c ↔ SymmGen (· ≤ ·) b c :=
  h.symmGen_congr .rfl

theorem AntisymmRel.symmGen_congr_right (h : AntisymmRel (· ≤ ·) b c) :
#print axioms AntisymmRel.symmGen_congr_right
    SymmGen (· ≤ ·) a b ↔ SymmGen (· ≤ ·) a c :=
  AntisymmRel.rfl.symmGen_congr h

end SymmGen

section Prod

variable (α β) [Preorder α] [Preorder β]

namespace Antisymmetrization

/-- The antisymmetrization of a product preorder is order isomorphic
to the product of antisymmetrizations. -/
def prodEquiv : Antisymmetrization (α × β) (· ≤ ·) ≃o
    Antisymmetrization α (· ≤ ·) × Antisymmetrization β (· ≤ ·) where
  toFun := Quotient.lift (fun ab ↦ (⟦ab.1⟧, ⟦ab.2⟧)) fun ab₁ ab₂ h ↦
    Prod.ext (Quotient.sound ⟨h.1.1, h.2.1⟩) (Quotient.sound ⟨h.1.2, h.2.2⟩)
  invFun := Function.uncurry <| Quotient.lift₂ (fun a b ↦ ⟦(a, b)⟧)
    fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ Quotient.sound ⟨⟨h₁.1, h₂.1⟩, h₁.2, h₂.2⟩
  left_inv := by rintro ⟨_⟩; rfl
  right_inv := by rintro ⟨⟨_⟩, ⟨_⟩⟩; rfl
  map_rel_iff' := by rintro ⟨_⟩ ⟨_⟩; rfl

@[simp] lemma prodEquiv_apply_mk {ab} : prodEquiv α β ⟦ab⟧ = (⟦ab.1⟧, ⟦ab.2⟧) := rfl
@[simp] lemma prodEquiv_symm_apply_mk {a b} : (prodEquiv α β).symm (⟦a⟧, ⟦b⟧) = ⟦(a, b)⟧ := rfl

end Antisymmetrization

end Prod

#print axioms AntisymmRel
#print axioms antisymmRel_swap
#print axioms antisymmRel_swap_apply
#print axioms AntisymmRel.refl
#print axioms AntisymmRel.rfl
#print axioms AntisymmRel.of_eq
#print axioms AntisymmRel.symm
#print axioms antisymmRel_comm
#print axioms AntisymmRel.trans
#print axioms AntisymmRel.decidableRel
#print axioms antisymmRel_iff_eq
#print axioms AntisymmRel.left
#print axioms AntisymmRel.right
#print axioms AntisymmRel.le
#print axioms AntisymmRel.ge
#print axioms AntisymmRel.setoid
#print axioms Antisymmetrization
#print axioms toAntisymmetrization
#print axioms ofAntisymmetrization
#print axioms Antisymmetrization.ind
#print axioms Antisymmetrization.induction_on
#print axioms toAntisymmetrization_ofAntisymmetrization
#print axioms le_iff_lt_or_antisymmRel
#print axioms le_of_le_of_antisymmRel
#print axioms le_of_antisymmRel_of_le
#print axioms lt_of_lt_of_antisymmRel
#print axioms lt_of_antisymmRel_of_lt
#print axioms not_lt_of_antisymmRel
#print axioms not_gt_of_antisymmRel
#print axioms not_antisymmRel_of_lt
#print axioms not_antisymmRel_of_gt
#print axioms AntisymmRel.le_congr
#print axioms AntisymmRel.le_congr_left
#print axioms AntisymmRel.le_congr_right
#print axioms AntisymmRel.lt_congr
#print axioms AntisymmRel.lt_congr_left
#print axioms AntisymmRel.lt_congr_right
#print axioms AntisymmRel.antisymmRel_congr
#print axioms AntisymmRel.antisymmRel_congr_left
#print axioms AntisymmRel.antisymmRel_congr_right
#print axioms AntisymmRel.image
#print axioms instPartialOrderAntisymmetrization
#print axioms antisymmetrization_fibration
#print axioms acc_antisymmetrization_iff
#print axioms wellFounded_antisymmetrization_iff
#print axioms wellFoundedLT_antisymmetrization_iff
#print axioms wellFoundedGT_antisymmetrization_iff
#print axioms toAntisymmetrization_le_toAntisymmetrization_iff
#print axioms toAntisymmetrization_lt_toAntisymmetrization_iff
#print axioms ofAntisymmetrization_le_ofAntisymmetrization_iff
#print axioms ofAntisymmetrization_lt_ofAntisymmetrization_iff
#print axioms toAntisymmetrization_mono
#print axioms liftFun_antisymmRel
#print axioms OrderHom.antisymmetrization
#print axioms OrderHom.coe_antisymmetrization
#print axioms OrderHom.antisymmetrization_apply
#print axioms OrderHom.antisymmetrization_apply_mk
#print axioms OrderEmbedding.ofAntisymmetrization
#print axioms OrderIso.dualAntisymmetrization
#print axioms OrderIso.dualAntisymmetrization_apply
#print axioms OrderIso.dualAntisymmetrization_symm_apply
#print axioms AntisymmRel.symmGen
#print axioms Relation.SymmGen.of_lt
#print axioms Relation.SymmGen.of_gt
#print axioms Relation.SymmGen.of_symmGen_of_antisymmRel
#print axioms Relation.SymmGen.of_antisymmRel_of_symmGen
#print axioms AntisymmRel.symmGen_congr
#print axioms AntisymmRel.symmGen_congr_left
#print axioms AntisymmRel.symmGen_congr_right
#print axioms prodEquiv

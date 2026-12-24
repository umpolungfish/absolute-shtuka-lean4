/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Lattice

/-!
# Monovariance of functions

Two functions *vary together* if a strict change in the first implies a change in the second.

This is in some sense a way to say that two functions `f : ι → α`, `g : ι → β` are "monotone
together", without actually having an order on `ι`.

This condition comes up in the rearrangement inequality. See `Algebra.Order.Rearrangement`.

## Main declarations

* `Monovary f g`: `f` monovaries with `g`. If `g i < g j`, then `f i ≤ f j`.
* `Antivary f g`: `f` antivaries with `g`. If `g i < g j`, then `f j ≤ f i`.
* `MonovaryOn f g s`: `f` monovaries with `g` on `s`.
* `AntivaryOn f g s`: `f` antivaries with `g` on `s`.
-/

@[expose] public section


open Function Set

variable {ι ι' α β γ : Type*}

section Preorder

variable [Preorder α] [Preorder β] [Preorder γ] {f : ι → α} {f' : α → γ} {g : ι → β}
  {s t : Set ι}

/-- `f` monovaries with `g` if `g i < g j` implies `f i ≤ f j`. -/
def Monovary (f : ι → α) (g : ι → β) : Prop :=
  ∀ ⦃i j⦄, g i < g j → f i ≤ f j

/-- `f` antivaries with `g` if `g i < g j` implies `f j ≤ f i`. -/
def Antivary (f : ι → α) (g : ι → β) : Prop :=
  ∀ ⦃i j⦄, g i < g j → f j ≤ f i

/-- `f` monovaries with `g` on `s` if `g i < g j` implies `f i ≤ f j` for all `i, j ∈ s`. -/
def MonovaryOn (f : ι → α) (g : ι → β) (s : Set ι) : Prop :=
  ∀ ⦃i⦄ (_ : i ∈ s) ⦃j⦄ (_ : j ∈ s), g i < g j → f i ≤ f j

/-- `f` antivaries with `g` on `s` if `g i < g j` implies `f j ≤ f i` for all `i, j ∈ s`. -/
def AntivaryOn (f : ι → α) (g : ι → β) (s : Set ι) : Prop :=
  ∀ ⦃i⦄ (_ : i ∈ s) ⦃j⦄ (_ : j ∈ s), g i < g j → f j ≤ f i

protected theorem Monovary.monovaryOn (h : Monovary f g) (s : Set ι) : MonovaryOn f g s :=
#print axioms Monovary.monovaryOn
  fun _ _ _ _ hij => h hij

protected theorem Antivary.antivaryOn (h : Antivary f g) (s : Set ι) : AntivaryOn f g s :=
#print axioms Antivary.antivaryOn
  fun _ _ _ _ hij => h hij

@[simp]
theorem MonovaryOn.empty : MonovaryOn f g ∅ := fun _ => False.elim
#print axioms MonovaryOn.empty

@[simp]
theorem AntivaryOn.empty : AntivaryOn f g ∅ := fun _ => False.elim
#print axioms AntivaryOn.empty

@[simp]
theorem monovaryOn_univ : MonovaryOn f g univ ↔ Monovary f g :=
#print axioms monovaryOn_univ
  ⟨fun h _ _ => h trivial trivial, fun h _ _ _ _ hij => h hij⟩

@[simp]
theorem antivaryOn_univ : AntivaryOn f g univ ↔ Antivary f g :=
#print axioms antivaryOn_univ
  ⟨fun h _ _ => h trivial trivial, fun h _ _ _ _ hij => h hij⟩

lemma monovaryOn_iff_monovary : MonovaryOn f g s ↔ Monovary (fun i : s ↦ f i) fun i ↦ g i := by
#print axioms monovaryOn_iff_monovary
  simp [Monovary, MonovaryOn]

lemma antivaryOn_iff_antivary : AntivaryOn f g s ↔ Antivary (fun i : s ↦ f i) fun i ↦ g i := by
#print axioms antivaryOn_iff_antivary
  simp [Antivary, AntivaryOn]

protected theorem MonovaryOn.subset (hst : s ⊆ t) (h : MonovaryOn f g t) : MonovaryOn f g s :=
#print axioms MonovaryOn.subset
  fun _ hi _ hj => h (hst hi) (hst hj)

protected theorem AntivaryOn.subset (hst : s ⊆ t) (h : AntivaryOn f g t) : AntivaryOn f g s :=
#print axioms AntivaryOn.subset
  fun _ hi _ hj => h (hst hi) (hst hj)

theorem monovary_const_left (g : ι → β) (a : α) : Monovary (const ι a) g := fun _ _ _ => le_rfl
#print axioms monovary_const_left

theorem antivary_const_left (g : ι → β) (a : α) : Antivary (const ι a) g := fun _ _ _ => le_rfl
#print axioms antivary_const_left

theorem monovary_const_right (f : ι → α) (b : β) : Monovary f (const ι b) := fun _ _ h =>
#print axioms monovary_const_right
  (h.ne rfl).elim

theorem antivary_const_right (f : ι → α) (b : β) : Antivary f (const ι b) := fun _ _ h =>
#print axioms antivary_const_right
  (h.ne rfl).elim

theorem monovary_self (f : ι → α) : Monovary f f := fun _ _ => le_of_lt
#print axioms monovary_self

theorem monovaryOn_self (f : ι → α) (s : Set ι) : MonovaryOn f f s := fun _ _ _ _ => le_of_lt
#print axioms monovaryOn_self

protected theorem Subsingleton.monovary [Subsingleton ι] (f : ι → α) (g : ι → β) : Monovary f g :=
#print axioms Subsingleton.monovary
  fun _ _ h => (ne_of_apply_ne _ h.ne <| Subsingleton.elim _ _).elim

protected theorem Subsingleton.antivary [Subsingleton ι] (f : ι → α) (g : ι → β) : Antivary f g :=
#print axioms Subsingleton.antivary
  fun _ _ h => (ne_of_apply_ne _ h.ne <| Subsingleton.elim _ _).elim

protected theorem Subsingleton.monovaryOn [Subsingleton ι] (f : ι → α) (g : ι → β) (s : Set ι) :
#print axioms Subsingleton.monovaryOn
    MonovaryOn f g s := fun _ _ _ _ h => (ne_of_apply_ne _ h.ne <| Subsingleton.elim _ _).elim

protected theorem Subsingleton.antivaryOn [Subsingleton ι] (f : ι → α) (g : ι → β) (s : Set ι) :
#print axioms Subsingleton.antivaryOn
    AntivaryOn f g s := fun _ _ _ _ h => (ne_of_apply_ne _ h.ne <| Subsingleton.elim _ _).elim

theorem monovaryOn_const_left (g : ι → β) (a : α) (s : Set ι) : MonovaryOn (const ι a) g s :=
#print axioms monovaryOn_const_left
  fun _ _ _ _ _ => le_rfl

theorem antivaryOn_const_left (g : ι → β) (a : α) (s : Set ι) : AntivaryOn (const ι a) g s :=
#print axioms antivaryOn_const_left
  fun _ _ _ _ _ => le_rfl

theorem monovaryOn_const_right (f : ι → α) (b : β) (s : Set ι) : MonovaryOn f (const ι b) s :=
#print axioms monovaryOn_const_right
  fun _ _ _ _ h => (h.ne rfl).elim

theorem antivaryOn_const_right (f : ι → α) (b : β) (s : Set ι) : AntivaryOn f (const ι b) s :=
#print axioms antivaryOn_const_right
  fun _ _ _ _ h => (h.ne rfl).elim

theorem Monovary.comp_right (h : Monovary f g) (k : ι' → ι) : Monovary (f ∘ k) (g ∘ k) :=
#print axioms Monovary.comp_right
  fun _ _ hij => h hij

theorem Antivary.comp_right (h : Antivary f g) (k : ι' → ι) : Antivary (f ∘ k) (g ∘ k) :=
#print axioms Antivary.comp_right
  fun _ _ hij => h hij

theorem MonovaryOn.comp_right (h : MonovaryOn f g s) (k : ι' → ι) :
#print axioms MonovaryOn.comp_right
    MonovaryOn (f ∘ k) (g ∘ k) (k ⁻¹' s) := fun _ hi _ hj => h hi hj

theorem AntivaryOn.comp_right (h : AntivaryOn f g s) (k : ι' → ι) :
#print axioms AntivaryOn.comp_right
    AntivaryOn (f ∘ k) (g ∘ k) (k ⁻¹' s) := fun _ hi _ hj => h hi hj

theorem Monovary.comp_monotone_left (h : Monovary f g) (hf : Monotone f') : Monovary (f' ∘ f) g :=
#print axioms Monovary.comp_monotone_left
  fun _ _ hij => hf <| h hij

theorem Monovary.comp_antitone_left (h : Monovary f g) (hf : Antitone f') : Antivary (f' ∘ f) g :=
#print axioms Monovary.comp_antitone_left
  fun _ _ hij => hf <| h hij

theorem Antivary.comp_monotone_left (h : Antivary f g) (hf : Monotone f') : Antivary (f' ∘ f) g :=
#print axioms Antivary.comp_monotone_left
  fun _ _ hij => hf <| h hij

theorem Antivary.comp_antitone_left (h : Antivary f g) (hf : Antitone f') : Monovary (f' ∘ f) g :=
#print axioms Antivary.comp_antitone_left
  fun _ _ hij => hf <| h hij

theorem MonovaryOn.comp_monotone_on_left (h : MonovaryOn f g s) (hf : Monotone f') :
#print axioms MonovaryOn.comp_monotone_on_left
    MonovaryOn (f' ∘ f) g s := fun _ hi _ hj hij => hf <| h hi hj hij

theorem MonovaryOn.comp_antitone_on_left (h : MonovaryOn f g s) (hf : Antitone f') :
#print axioms MonovaryOn.comp_antitone_on_left
    AntivaryOn (f' ∘ f) g s := fun _ hi _ hj hij => hf <| h hi hj hij

theorem AntivaryOn.comp_monotone_on_left (h : AntivaryOn f g s) (hf : Monotone f') :
#print axioms AntivaryOn.comp_monotone_on_left
    AntivaryOn (f' ∘ f) g s := fun _ hi _ hj hij => hf <| h hi hj hij

theorem AntivaryOn.comp_antitone_on_left (h : AntivaryOn f g s) (hf : Antitone f') :
#print axioms AntivaryOn.comp_antitone_on_left
    MonovaryOn (f' ∘ f) g s := fun _ hi _ hj hij => hf <| h hi hj hij

section OrderDual

open OrderDual

theorem Monovary.dual : Monovary f g → Monovary (toDual ∘ f) (toDual ∘ g) :=
#print axioms Monovary.dual
  swap

theorem Antivary.dual : Antivary f g → Antivary (toDual ∘ f) (toDual ∘ g) :=
#print axioms Antivary.dual
  swap

theorem Monovary.dual_left : Monovary f g → Antivary (toDual ∘ f) g :=
#print axioms Monovary.dual_left
  id

theorem Antivary.dual_left : Antivary f g → Monovary (toDual ∘ f) g :=
#print axioms Antivary.dual_left
  id

theorem Monovary.dual_right : Monovary f g → Antivary f (toDual ∘ g) :=
#print axioms Monovary.dual_right
  swap

theorem Antivary.dual_right : Antivary f g → Monovary f (toDual ∘ g) :=
#print axioms Antivary.dual_right
  swap

theorem MonovaryOn.dual : MonovaryOn f g s → MonovaryOn (toDual ∘ f) (toDual ∘ g) s :=
#print axioms MonovaryOn.dual
  swap₂

theorem AntivaryOn.dual : AntivaryOn f g s → AntivaryOn (toDual ∘ f) (toDual ∘ g) s :=
#print axioms AntivaryOn.dual
  swap₂

theorem MonovaryOn.dual_left : MonovaryOn f g s → AntivaryOn (toDual ∘ f) g s :=
#print axioms MonovaryOn.dual_left
  id

theorem AntivaryOn.dual_left : AntivaryOn f g s → MonovaryOn (toDual ∘ f) g s :=
#print axioms AntivaryOn.dual_left
  id

theorem MonovaryOn.dual_right : MonovaryOn f g s → AntivaryOn f (toDual ∘ g) s :=
#print axioms MonovaryOn.dual_right
  swap₂

theorem AntivaryOn.dual_right : AntivaryOn f g s → MonovaryOn f (toDual ∘ g) s :=
#print axioms AntivaryOn.dual_right
  swap₂

@[simp]
theorem monovary_toDual_left : Monovary (toDual ∘ f) g ↔ Antivary f g :=
#print axioms monovary_toDual_left
  Iff.rfl

@[simp]
theorem monovary_toDual_right : Monovary f (toDual ∘ g) ↔ Antivary f g :=
#print axioms monovary_toDual_right
  forall_swap

@[simp]
theorem antivary_toDual_left : Antivary (toDual ∘ f) g ↔ Monovary f g :=
#print axioms antivary_toDual_left
  Iff.rfl

@[simp]
theorem antivary_toDual_right : Antivary f (toDual ∘ g) ↔ Monovary f g :=
#print axioms antivary_toDual_right
  forall_swap

@[simp]
theorem monovaryOn_toDual_left : MonovaryOn (toDual ∘ f) g s ↔ AntivaryOn f g s :=
#print axioms monovaryOn_toDual_left
  Iff.rfl

@[simp]
theorem monovaryOn_toDual_right : MonovaryOn f (toDual ∘ g) s ↔ AntivaryOn f g s :=
#print axioms monovaryOn_toDual_right
  forall₂_swap

@[simp]
theorem antivaryOn_toDual_left : AntivaryOn (toDual ∘ f) g s ↔ MonovaryOn f g s :=
#print axioms antivaryOn_toDual_left
  Iff.rfl

@[simp]
theorem antivaryOn_toDual_right : AntivaryOn f (toDual ∘ g) s ↔ MonovaryOn f g s :=
#print axioms antivaryOn_toDual_right
  forall₂_swap

end OrderDual

section PartialOrder

variable [PartialOrder ι]

@[simp]
theorem monovary_id_iff : Monovary f id ↔ Monotone f :=
#print axioms monovary_id_iff
  monotone_iff_forall_lt.symm

@[simp]
theorem antivary_id_iff : Antivary f id ↔ Antitone f :=
#print axioms antivary_id_iff
  antitone_iff_forall_lt.symm

@[simp]
theorem monovaryOn_id_iff : MonovaryOn f id s ↔ MonotoneOn f s :=
#print axioms monovaryOn_id_iff
  monotoneOn_iff_forall_lt.symm

@[simp]
theorem antivaryOn_id_iff : AntivaryOn f id s ↔ AntitoneOn f s :=
#print axioms antivaryOn_id_iff
  antitoneOn_iff_forall_lt.symm

lemma StrictMono.trans_monovary (hf : StrictMono f) (h : Monovary g f) : Monotone g :=
#print axioms StrictMono.trans_monovary
  monotone_iff_forall_lt.2 fun _a _b hab ↦ h <| hf hab

lemma StrictMono.trans_antivary (hf : StrictMono f) (h : Antivary g f) : Antitone g :=
#print axioms StrictMono.trans_antivary
  antitone_iff_forall_lt.2 fun _a _b hab ↦ h <| hf hab

lemma StrictAnti.trans_monovary (hf : StrictAnti f) (h : Monovary g f) : Antitone g :=
#print axioms StrictAnti.trans_monovary
  antitone_iff_forall_lt.2 fun _a _b hab ↦ h <| hf hab

lemma StrictAnti.trans_antivary (hf : StrictAnti f) (h : Antivary g f) : Monotone g :=
#print axioms StrictAnti.trans_antivary
  monotone_iff_forall_lt.2 fun _a _b hab ↦ h <| hf hab

lemma StrictMonoOn.trans_monovaryOn (hf : StrictMonoOn f s) (h : MonovaryOn g f s) :
#print axioms StrictMonoOn.trans_monovaryOn
    MonotoneOn g s := monotoneOn_iff_forall_lt.2 fun _a ha _b hb hab ↦ h ha hb <| hf ha hb hab

lemma StrictMonoOn.trans_antivaryOn (hf : StrictMonoOn f s) (h : AntivaryOn g f s) :
#print axioms StrictMonoOn.trans_antivaryOn
    AntitoneOn g s := antitoneOn_iff_forall_lt.2 fun _a ha _b hb hab ↦ h ha hb <| hf ha hb hab

lemma StrictAntiOn.trans_monovaryOn (hf : StrictAntiOn f s) (h : MonovaryOn g f s) :
#print axioms StrictAntiOn.trans_monovaryOn
    AntitoneOn g s := antitoneOn_iff_forall_lt.2 fun _a ha _b hb hab ↦ h hb ha <| hf ha hb hab

lemma StrictAntiOn.trans_antivaryOn (hf : StrictAntiOn f s) (h : AntivaryOn g f s) :
#print axioms StrictAntiOn.trans_antivaryOn
    MonotoneOn g s := monotoneOn_iff_forall_lt.2 fun _a ha _b hb hab ↦ h hb ha <| hf ha hb hab

end PartialOrder

variable [LinearOrder ι]

protected theorem Monotone.monovary (hf : Monotone f) (hg : Monotone g) : Monovary f g :=
#print axioms Monotone.monovary
  fun _ _ hij => hf (hg.reflect_lt hij).le

protected theorem Monotone.antivary (hf : Monotone f) (hg : Antitone g) : Antivary f g :=
#print axioms Monotone.antivary
  (hf.monovary hg.dual_right).dual_right

protected theorem Antitone.monovary (hf : Antitone f) (hg : Antitone g) : Monovary f g :=
#print axioms Antitone.monovary
  (hf.dual_right.antivary hg).dual_left

protected theorem Antitone.antivary (hf : Antitone f) (hg : Monotone g) : Antivary f g :=
#print axioms Antitone.antivary
  (hf.monovary hg.dual_right).dual_right

protected theorem MonotoneOn.monovaryOn (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
#print axioms MonotoneOn.monovaryOn
    MonovaryOn f g s := fun _ hi _ hj hij => hf hi hj (hg.reflect_lt hi hj hij).le

protected theorem MonotoneOn.antivaryOn (hf : MonotoneOn f s) (hg : AntitoneOn g s) :
#print axioms MonotoneOn.antivaryOn
    AntivaryOn f g s :=
  (hf.monovaryOn hg.dual_right).dual_right

protected theorem AntitoneOn.monovaryOn (hf : AntitoneOn f s) (hg : AntitoneOn g s) :
#print axioms AntitoneOn.monovaryOn
    MonovaryOn f g s :=
  (hf.dual_right.antivaryOn hg).dual_left

protected theorem AntitoneOn.antivaryOn (hf : AntitoneOn f s) (hg : MonotoneOn g s) :
#print axioms AntitoneOn.antivaryOn
    AntivaryOn f g s :=
  (hf.monovaryOn hg.dual_right).dual_right

end Preorder

section LinearOrder

variable [Preorder α] [LinearOrder β] [Preorder γ] {f : ι → α} {g : ι → β} {g' : β → γ}
  {s : Set ι}

theorem MonovaryOn.comp_monotoneOn_right (h : MonovaryOn f g s) (hg : MonotoneOn g' (g '' s)) :
#print axioms MonovaryOn.comp_monotoneOn_right
    MonovaryOn f (g' ∘ g) s := fun _ hi _ hj hij =>
  h hi hj <| hg.reflect_lt (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hij

theorem MonovaryOn.comp_antitoneOn_right (h : MonovaryOn f g s) (hg : AntitoneOn g' (g '' s)) :
#print axioms MonovaryOn.comp_antitoneOn_right
    AntivaryOn f (g' ∘ g) s := fun _ hi _ hj hij =>
  h hj hi <| hg.reflect_lt (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hij

theorem AntivaryOn.comp_monotoneOn_right (h : AntivaryOn f g s) (hg : MonotoneOn g' (g '' s)) :
#print axioms AntivaryOn.comp_monotoneOn_right
    AntivaryOn f (g' ∘ g) s := fun _ hi _ hj hij =>
  h hi hj <| hg.reflect_lt (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hij

theorem AntivaryOn.comp_antitoneOn_right (h : AntivaryOn f g s) (hg : AntitoneOn g' (g '' s)) :
#print axioms AntivaryOn.comp_antitoneOn_right
    MonovaryOn f (g' ∘ g) s := fun _ hi _ hj hij =>
  h hj hi <| hg.reflect_lt (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) hij

@[symm]
protected theorem Monovary.symm (h : Monovary f g) : Monovary g f := fun _ _ hf =>
#print axioms Monovary.symm
  le_of_not_gt fun hg => hf.not_ge <| h hg

@[symm]
protected theorem Antivary.symm (h : Antivary f g) : Antivary g f := fun _ _ hf =>
#print axioms Antivary.symm
  le_of_not_gt fun hg => hf.not_ge <| h hg

@[symm]
protected theorem MonovaryOn.symm (h : MonovaryOn f g s) : MonovaryOn g f s := fun _ hi _ hj hf =>
#print axioms MonovaryOn.symm
  le_of_not_gt fun hg => hf.not_ge <| h hj hi hg

@[symm]
protected theorem AntivaryOn.symm (h : AntivaryOn f g s) : AntivaryOn g f s := fun _ hi _ hj hf =>
#print axioms AntivaryOn.symm
  le_of_not_gt fun hg => hf.not_ge <| h hi hj hg

end LinearOrder

section LinearOrder

variable [LinearOrder α] [LinearOrder β] {f : ι → α} {g : ι → β} {s : Set ι}

theorem monovary_comm : Monovary f g ↔ Monovary g f :=
#print axioms monovary_comm
  ⟨Monovary.symm, Monovary.symm⟩

theorem antivary_comm : Antivary f g ↔ Antivary g f :=
#print axioms antivary_comm
  ⟨Antivary.symm, Antivary.symm⟩

theorem monovaryOn_comm : MonovaryOn f g s ↔ MonovaryOn g f s :=
#print axioms monovaryOn_comm
  ⟨MonovaryOn.symm, MonovaryOn.symm⟩

theorem antivaryOn_comm : AntivaryOn f g s ↔ AntivaryOn g f s :=
#print axioms antivaryOn_comm
  ⟨AntivaryOn.symm, AntivaryOn.symm⟩

end LinearOrder

#print axioms Monovary
#print axioms Antivary
#print axioms MonovaryOn
#print axioms AntivaryOn
#print axioms Monovary.monovaryOn
#print axioms Antivary.antivaryOn
#print axioms MonovaryOn.empty
#print axioms AntivaryOn.empty
#print axioms monovaryOn_univ
#print axioms antivaryOn_univ
#print axioms monovaryOn_iff_monovary
#print axioms antivaryOn_iff_antivary
#print axioms MonovaryOn.subset
#print axioms AntivaryOn.subset
#print axioms monovary_const_left
#print axioms antivary_const_left
#print axioms monovary_const_right
#print axioms antivary_const_right
#print axioms monovary_self
#print axioms monovaryOn_self
#print axioms Subsingleton.monovary
#print axioms Subsingleton.antivary
#print axioms Subsingleton.monovaryOn
#print axioms Subsingleton.antivaryOn
#print axioms monovaryOn_const_left
#print axioms antivaryOn_const_left
#print axioms monovaryOn_const_right
#print axioms antivaryOn_const_right
#print axioms Monovary.comp_right
#print axioms Antivary.comp_right
#print axioms MonovaryOn.comp_right
#print axioms AntivaryOn.comp_right
#print axioms Monovary.comp_monotone_left
#print axioms Monovary.comp_antitone_left
#print axioms Antivary.comp_monotone_left
#print axioms Antivary.comp_antitone_left
#print axioms MonovaryOn.comp_monotone_on_left
#print axioms MonovaryOn.comp_antitone_on_left
#print axioms AntivaryOn.comp_monotone_on_left
#print axioms AntivaryOn.comp_antitone_on_left
#print axioms Monovary.dual
#print axioms Antivary.dual
#print axioms Monovary.dual_left
#print axioms Antivary.dual_left
#print axioms Monovary.dual_right
#print axioms Antivary.dual_right
#print axioms MonovaryOn.dual
#print axioms AntivaryOn.dual
#print axioms MonovaryOn.dual_left
#print axioms AntivaryOn.dual_left
#print axioms MonovaryOn.dual_right
#print axioms AntivaryOn.dual_right
#print axioms monovary_toDual_left
#print axioms monovary_toDual_right
#print axioms antivary_toDual_left
#print axioms antivary_toDual_right
#print axioms monovaryOn_toDual_left
#print axioms monovaryOn_toDual_right
#print axioms antivaryOn_toDual_left
#print axioms antivaryOn_toDual_right
#print axioms monovary_id_iff
#print axioms antivary_id_iff
#print axioms monovaryOn_id_iff
#print axioms antivaryOn_id_iff
#print axioms StrictMono.trans_monovary
#print axioms StrictMono.trans_antivary
#print axioms StrictAnti.trans_monovary
#print axioms StrictAnti.trans_antivary
#print axioms StrictMonoOn.trans_monovaryOn
#print axioms StrictMonoOn.trans_antivaryOn
#print axioms StrictAntiOn.trans_monovaryOn
#print axioms StrictAntiOn.trans_antivaryOn
#print axioms Monotone.monovary
#print axioms Monotone.antivary
#print axioms Antitone.monovary
#print axioms Antitone.antivary
#print axioms MonotoneOn.monovaryOn
#print axioms MonotoneOn.antivaryOn
#print axioms AntitoneOn.monovaryOn
#print axioms AntitoneOn.antivaryOn
#print axioms MonovaryOn.comp_monotoneOn_right
#print axioms MonovaryOn.comp_antitoneOn_right
#print axioms AntivaryOn.comp_monotoneOn_right
#print axioms AntivaryOn.comp_antitoneOn_right
#print axioms Monovary.symm
#print axioms Antivary.symm
#print axioms MonovaryOn.symm
#print axioms AntivaryOn.symm
#print axioms monovary_comm
#print axioms antivary_comm
#print axioms monovaryOn_comm
#print axioms antivaryOn_comm

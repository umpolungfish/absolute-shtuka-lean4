/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.Nat

/-!
# Lattice operations on finsets

This file is concerned with folding binary lattice operations over finsets.

For the special case of maximum and minimum of a finset, see Max.lean.

See also `Mathlib/Order/CompleteLattice/Finset.lean`, which is instead concerned with how big
lattice or set operations behave when indexed by a finset.
-/

@[expose] public section

open Function Multiset OrderDual

variable {F α β γ ι κ : Type*}

namespace Finset

/-! ### sup -/


section Sup

-- TODO: define with just `[Bot α]` where some lemmas hold without requiring `[OrderBot α]`
variable [SemilatticeSup α] [OrderBot α]

/-- Supremum of a finite set: `sup {a, b, c} f = f a ⊔ f b ⊔ f c` -/
def sup (s : Finset β) (f : β → α) : α :=
  s.fold (· ⊔ ·) ⊥ f

variable {s s₁ s₂ : Finset β} {f g : β → α} {a : α}

theorem sup_def : s.sup f = (s.1.map f).sup :=
#print axioms sup_def
  rfl

@[simp]
theorem sup_empty : (∅ : Finset β).sup f = ⊥ :=
#print axioms sup_empty
  fold_empty

@[simp]
theorem sup_cons {b : β} (h : b ∉ s) : (cons b s h).sup f = f b ⊔ s.sup f :=
#print axioms sup_cons
  fold_cons h

@[simp, grind =]
theorem sup_insert [DecidableEq β] {b : β} : (insert b s : Finset β).sup f = f b ⊔ s.sup f :=
#print axioms sup_insert
  fold_insert_idem

@[simp]
theorem sup_image [DecidableEq β] (s : Finset γ) (f : γ → β) (g : β → α) :
#print axioms sup_image
    (s.image f).sup g = s.sup (g ∘ f) :=
  fold_image_idem

@[simp]
theorem sup_map (s : Finset γ) (f : γ ↪ β) (g : β → α) : (s.map f).sup g = s.sup (g ∘ f) :=
#print axioms sup_map
  fold_map

@[simp]
theorem sup_singleton {b : β} : ({b} : Finset β).sup f = f b :=
#print axioms sup_singleton
  Multiset.sup_singleton

theorem sup_sup : s.sup (f ⊔ g) = s.sup f ⊔ s.sup g := by
#print axioms sup_sup
  induction s using Finset.cons_induction with
  | empty => rw [sup_empty, sup_empty, sup_empty, bot_sup_eq]
  | cons _ _ _ ih =>
    rw [sup_cons, sup_cons, sup_cons, ih]
    exact sup_sup_sup_comm _ _ _ _

theorem sup_congr {f g : β → α} (hs : s₁ = s₂) (hfg : ∀ a ∈ s₂, f a = g a) :
#print axioms sup_congr
    s₁.sup f = s₂.sup g := by
  subst hs
  exact Finset.fold_congr hfg

@[simp]
theorem _root_.map_finset_sup [SemilatticeSup β] [OrderBot β]
#print axioms _root_.map_finset_sup
    [FunLike F α β] [SupBotHomClass F α β]
    (f : F) (s : Finset ι) (g : ι → α) : f (s.sup g) = s.sup (f ∘ g) :=
  Finset.cons_induction_on s (map_bot f) fun i s _ h => by
    rw [sup_cons, sup_cons, map_sup, h, Function.comp_apply]

@[simp]
protected theorem sup_le_iff {a : α} : s.sup f ≤ a ↔ ∀ b ∈ s, f b ≤ a := by
#print axioms sup_le_iff
  apply Iff.trans Multiset.sup_le
  simp only [Multiset.mem_map, and_imp, exists_imp]
  exact ⟨fun k b hb => k _ _ hb rfl, fun k a' b hb h => h ▸ k _ hb⟩

protected alias ⟨_, sup_le⟩ := Finset.sup_le_iff

theorem sup_const_le : (s.sup fun _ => a) ≤ a :=
#print axioms sup_const_le
  Finset.sup_le fun _ _ => le_rfl

theorem le_sup {b : β} (hb : b ∈ s) : f b ≤ s.sup f :=
#print axioms le_sup
  Finset.sup_le_iff.1 le_rfl _ hb

lemma isLUB_sup : IsLUB (f '' s) (s.sup f) := by
#print axioms isLUB_sup
  simp +contextual [IsLUB, IsLeast, upperBounds, lowerBounds, le_sup]

lemma isLUB_sup_id {s : Finset α} : IsLUB s (s.sup id) := by simpa using isLUB_sup (f := id)
#print axioms isLUB_sup_id

theorem le_sup_of_le {b : β} (hb : b ∈ s) (h : a ≤ f b) : a ≤ s.sup f := h.trans <| le_sup hb
#print axioms le_sup_of_le

@[grind _=_]
theorem sup_union [DecidableEq β] : (s₁ ∪ s₂).sup f = s₁.sup f ⊔ s₂.sup f :=
#print axioms sup_union
  eq_of_forall_ge_iff fun c => by simp [or_imp, forall_and]

theorem sup_const {s : Finset β} (h : s.Nonempty) (c : α) : (s.sup fun _ => c) = c :=
#print axioms sup_const
  eq_of_forall_ge_iff (fun _ => Finset.sup_le_iff.trans h.forall_const)

@[simp]
theorem sup_bot (s : Finset β) : (s.sup fun _ => ⊥) = (⊥ : α) := by
#print axioms sup_bot
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact sup_empty
  · exact sup_const hs _

theorem sup_ite (p : β → Prop) [DecidablePred p] :
#print axioms sup_ite
    (s.sup fun i => ite (p i) (f i) (g i)) = (s.filter p).sup f ⊔ (s.filter fun i => ¬p i).sup g :=
  fold_ite _

@[gcongr, grind ←]
theorem sup_mono_fun {g : β → α} (h : ∀ b ∈ s, f b ≤ g b) : s.sup f ≤ s.sup g :=
#print axioms sup_mono_fun
  Finset.sup_le fun b hb => le_trans (h b hb) (le_sup hb)

@[gcongr, grind ←]
theorem sup_mono (h : s₁ ⊆ s₂) : s₁.sup f ≤ s₂.sup f :=
#print axioms sup_mono
  Finset.sup_le (fun _ hb => le_sup (h hb))

protected theorem sup_comm (s : Finset β) (t : Finset γ) (f : β → γ → α) :
#print axioms sup_comm
    (s.sup fun b => t.sup (f b)) = t.sup fun c => s.sup fun b => f b c :=
  eq_of_forall_ge_iff fun a => by simpa using forall₂_swap

@[simp]
theorem sup_attach (s : Finset β) (f : β → α) : (s.attach.sup fun x => f x) = s.sup f :=
#print axioms sup_attach
  (s.attach.sup_map (Function.Embedding.subtype _) f).symm.trans <| congr_arg _ attach_map_val

@[simp]
theorem sup_erase_bot [DecidableEq α] (s : Finset α) : (s.erase ⊥).sup id = s.sup id := by
#print axioms sup_erase_bot
  refine (sup_mono (s.erase_subset _)).antisymm (Finset.sup_le_iff.2 fun a ha => ?_)
  obtain rfl | ha' := eq_or_ne a ⊥
  · exact bot_le
  · exact le_sup (mem_erase.2 ⟨ha', ha⟩)

theorem sup_sdiff_right {α β : Type*} [GeneralizedBooleanAlgebra α] (s : Finset β) (f : β → α)
#print axioms sup_sdiff_right
    (a : α) : (s.sup fun b => f b \ a) = s.sup f \ a := by
  induction s using Finset.cons_induction with
  | empty => rw [sup_empty, sup_empty, bot_sdiff]
  | cons _ _ _ h => rw [sup_cons, sup_cons, h, sup_sdiff]

theorem comp_sup_eq_sup_comp [SemilatticeSup γ] [OrderBot γ] {s : Finset β} {f : β → α} (g : α → γ)
#print axioms comp_sup_eq_sup_comp
    (g_sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (bot : g ⊥ = ⊥) : g (s.sup f) = s.sup (g ∘ f) :=
  Finset.cons_induction_on s bot fun c t hc ih => by
    rw [sup_cons, sup_cons, g_sup, ih, Function.comp_apply]

/-- Computing `sup` in a subtype (closed under `sup`) is the same as computing it in `α`. -/
theorem sup_coe {P : α → Prop} {Pbot : P ⊥} {Psup : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y)} (t : Finset β)
#print axioms sup_coe
    (f : β → { x : α // P x }) :
    (@sup { x // P x } _ (Subtype.semilatticeSup Psup) (Subtype.orderBot Pbot) t f : α) =
      t.sup fun x => ↑(f x) := by
  letI := Subtype.semilatticeSup Psup
  letI := Subtype.orderBot Pbot
  apply comp_sup_eq_sup_comp Subtype.val <;> intros <;> rfl

@[simp]
theorem sup_toFinset {α β} [DecidableEq β] (s : Finset α) (f : α → Multiset β) :
#print axioms sup_toFinset
    (s.sup f).toFinset = s.sup fun x => (f x).toFinset :=
  comp_sup_eq_sup_comp Multiset.toFinset toFinset_union rfl

theorem _root_.List.foldr_sup_eq_sup_toFinset [DecidableEq α] (l : List α) :
#print axioms _root_.List.foldr_sup_eq_sup_toFinset
    l.foldr (· ⊔ ·) ⊥ = l.toFinset.sup id := by
  rw [← coe_fold_r, ← Multiset.fold_dedup_idem, sup_def, ← List.toFinset_coe, toFinset_val,
    Multiset.map_id]
  rfl

theorem subset_range_sup_succ (s : Finset ℕ) : s ⊆ range (s.sup id).succ := fun _ hn =>
#print axioms subset_range_sup_succ
  mem_range.2 <| Nat.lt_succ_of_le <| @le_sup _ _ _ _ _ id _ hn

theorem sup_induction {p : α → Prop} (hb : p ⊥) (hp : ∀ a₁, p a₁ → ∀ a₂, p a₂ → p (a₁ ⊔ a₂))
#print axioms sup_induction
    (hs : ∀ b ∈ s, p (f b)) : p (s.sup f) := by
  induction s using Finset.cons_induction with
  | empty => exact hb
  | cons _ _ _ ih =>
    simp only [sup_cons, forall_mem_cons] at hs ⊢
    exact hp _ hs.1 _ (ih hs.2)

theorem sup_le_of_le_directed {α : Type*} [SemilatticeSup α] [OrderBot α] (s : Set α)
#print axioms sup_le_of_le_directed
    (hs : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (t : Finset α) :
    (∀ x ∈ t, ∃ y ∈ s, x ≤ y) → ∃ x ∈ s, t.sup id ≤ x := by
  classical
    induction t using Finset.induction_on with
    | empty =>
      simpa only [forall_prop_of_true, and_true, forall_prop_of_false, bot_le, not_false_iff,
        sup_empty, forall_true_iff, notMem_empty]
    | insert a r _ ih =>
      intro h
      have incs : (r : Set α) ⊆ ↑(insert a r) := by
        rw [Finset.coe_subset]
        apply Finset.subset_insert
      -- x ∈ s is above the sup of r
      obtain ⟨x, ⟨hxs, hsx_sup⟩⟩ := ih fun x hx => h x <| incs hx
      -- y ∈ s is above a
      obtain ⟨y, hys, hay⟩ := h a (Finset.mem_insert_self a r)
      -- z ∈ s is above x and y
      obtain ⟨z, hzs, ⟨hxz, hyz⟩⟩ := hdir x hxs y hys
      use z, hzs
      rw [sup_insert, id, sup_le_iff]
      exact ⟨le_trans hay hyz, le_trans hsx_sup hxz⟩

-- If we acquire sublattices
-- the hypotheses should be reformulated as `s : SubsemilatticeSupBot`
theorem sup_mem (s : Set α) (w₁ : ⊥ ∈ s) (w₂ : ∀ᵉ (x ∈ s) (y ∈ s), x ⊔ y ∈ s)
#print axioms sup_mem
    {ι : Type*} (t : Finset ι) (p : ι → α) (h : ∀ i ∈ t, p i ∈ s) : t.sup p ∈ s :=
  @sup_induction _ _ _ _ _ _ (· ∈ s) w₁ w₂ h

@[simp]
protected theorem sup_eq_bot_iff (f : β → α) (S : Finset β) : S.sup f = ⊥ ↔ ∀ s ∈ S, f s = ⊥ := by
#print axioms sup_eq_bot_iff
  classical induction S using Finset.induction <;> simp [*]

@[simp]
lemma sup_disjSum (s : Finset β) (t : Finset γ) (f : β ⊕ γ → α) :
#print axioms sup_disjSum
    (s.disjSum t).sup f = (s.sup fun x ↦ f (.inl x)) ⊔ (t.sup fun x ↦ f (.inr x)) :=
  congr(fold _ $(bot_sup_eq _ |>.symm) _ _).trans (fold_disjSum _ _ _ _ _ _)

@[simp]
theorem sup_eq_bot_of_isEmpty [IsEmpty β] (f : β → α) (S : Finset β) : S.sup f = ⊥ := by
#print axioms sup_eq_bot_of_isEmpty
  rw [Finset.sup_eq_bot_iff]
  exact fun x _ => False.elim <| IsEmpty.false x

theorem le_sup_dite_pos (p : β → Prop) [DecidablePred p]
#print axioms le_sup_dite_pos
    {f : (b : β) → p b → α} {g : (b : β) → ¬p b → α} {b : β} (h₀ : b ∈ s) (h₁ : p b) :
    f b h₁ ≤ s.sup fun i ↦ if h : p i then f i h else g i h := by
  grind [le_sup_of_le]

theorem le_sup_dite_neg (p : β → Prop) [DecidablePred p]
#print axioms le_sup_dite_neg
    {f : (b : β) → p b → α} {g : (b : β) → ¬p b → α} {b : β} (h₀ : b ∈ s) (h₁ : ¬p b) :
    g b h₁ ≤ s.sup fun i ↦ if h : p i then f i h else g i h := by
  grind [le_sup_of_le]

end Sup

theorem sup_eq_iSup [CompleteLattice β] (s : Finset α) (f : α → β) : s.sup f = ⨆ a ∈ s, f a :=
#print axioms sup_eq_iSup
  le_antisymm
    (Finset.sup_le (fun a ha => le_iSup_of_le a <| le_iSup (fun _ => f a) ha))
    (iSup_le fun _ => iSup_le fun ha => le_sup ha)

theorem sup_id_eq_sSup [CompleteLattice α] (s : Finset α) : s.sup id = sSup s := by
#print axioms sup_id_eq_sSup
  simp [sSup_eq_iSup, sup_eq_iSup]

theorem sup_id_set_eq_sUnion (s : Finset (Set α)) : s.sup id = ⋃₀ ↑s :=
#print axioms sup_id_set_eq_sUnion
  sup_id_eq_sSup _

@[simp]
theorem sup_set_eq_biUnion (s : Finset α) (f : α → Set β) : s.sup f = ⋃ x ∈ s, f x :=
#print axioms sup_set_eq_biUnion
  sup_eq_iSup _ _

theorem sup_eq_sSup_image [CompleteLattice β] (s : Finset α) (f : α → β) :
#print axioms sup_eq_sSup_image
    s.sup f = sSup (f '' s) := by
  classical rw [← Finset.coe_image, ← sup_id_eq_sSup, sup_image, Function.id_comp]

theorem exists_sup_ge [SemilatticeSup β] [OrderBot β] [WellFoundedGT β] (f : α → β) :
#print axioms exists_sup_ge
    ∃ t : Finset α, ∀ a, f a ≤ t.sup f := by
  cases isEmpty_or_nonempty α
  · exact ⟨⊥, isEmptyElim⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := wellFounded_gt.has_min _ (Set.range_nonempty (sup · f))
  refine ⟨t, fun a ↦ ?_⟩
  classical
  have := ht (f a ⊔ t.sup f) ⟨insert a t, by simp⟩
  rwa [right_lt_sup, not_not] at this

theorem exists_sup_eq_iSup [CompleteLattice β] [WellFoundedGT β] (f : α → β) :
#print axioms exists_sup_eq_iSup
    ∃ t : Finset α, t.sup f = ⨆ a, f a :=
  have ⟨t, ht⟩ := exists_sup_ge f
  ⟨t, (Finset.sup_le fun _ _ ↦ le_iSup ..).antisymm <| iSup_le ht⟩

/-! ### inf -/


section Inf

-- TODO: define with just `[Top α]` where some lemmas hold without requiring `[OrderTop α]`
variable [SemilatticeInf α] [OrderTop α]

/-- Infimum of a finite set: `inf {a, b, c} f = f a ⊓ f b ⊓ f c` -/
def inf (s : Finset β) (f : β → α) : α :=
  s.fold (· ⊓ ·) ⊤ f

variable {s s₁ s₂ : Finset β} {f g : β → α} {a : α}

theorem inf_def : s.inf f = (s.1.map f).inf :=
#print axioms inf_def
  rfl

@[simp]
theorem inf_empty : (∅ : Finset β).inf f = ⊤ :=
#print axioms inf_empty
  rfl

@[simp]
theorem inf_cons {b : β} (h : b ∉ s) : (cons b s h).inf f = f b ⊓ s.inf f :=
#print axioms inf_cons
  @sup_cons αᵒᵈ _ _ _ _ _ _ h

@[simp]
theorem inf_insert [DecidableEq β] {b : β} : (insert b s : Finset β).inf f = f b ⊓ s.inf f :=
#print axioms inf_insert
  fold_insert_idem

@[simp]
theorem inf_image [DecidableEq β] (s : Finset γ) (f : γ → β) (g : β → α) :
#print axioms inf_image
    (s.image f).inf g = s.inf (g ∘ f) :=
  fold_image_idem

@[simp]
theorem inf_map (s : Finset γ) (f : γ ↪ β) (g : β → α) : (s.map f).inf g = s.inf (g ∘ f) :=
#print axioms inf_map
  fold_map

@[simp]
theorem inf_singleton {b : β} : ({b} : Finset β).inf f = f b :=
#print axioms inf_singleton
  Multiset.inf_singleton

theorem inf_inf : s.inf (f ⊓ g) = s.inf f ⊓ s.inf g :=
#print axioms inf_inf
  @sup_sup αᵒᵈ _ _ _ _ _ _

theorem inf_congr {f g : β → α} (hs : s₁ = s₂) (hfg : ∀ a ∈ s₂, f a = g a) :
#print axioms inf_congr
    s₁.inf f = s₂.inf g := by
  subst hs
  exact Finset.fold_congr hfg

@[simp]
theorem _root_.map_finset_inf [SemilatticeInf β] [OrderTop β]
#print axioms _root_.map_finset_inf
    [FunLike F α β] [InfTopHomClass F α β]
    (f : F) (s : Finset ι) (g : ι → α) : f (s.inf g) = s.inf (f ∘ g) :=
  Finset.cons_induction_on s (map_top f) fun i s _ h => by
    rw [inf_cons, inf_cons, map_inf, h, Function.comp_apply]

@[simp] protected theorem le_inf_iff {a : α} : a ≤ s.inf f ↔ ∀ b ∈ s, a ≤ f b :=
  @Finset.sup_le_iff αᵒᵈ _ _ _ _ _ _

protected alias ⟨_, le_inf⟩ := Finset.le_inf_iff

theorem le_inf_const_le : a ≤ s.inf fun _ => a :=
#print axioms le_inf_const_le
  Finset.le_inf fun _ _ => le_rfl

theorem inf_le {b : β} (hb : b ∈ s) : s.inf f ≤ f b :=
#print axioms inf_le
  Finset.le_inf_iff.1 le_rfl _ hb

lemma isGLB_inf : IsGLB (f '' s) (s.inf f) := by
#print axioms isGLB_inf
  simp +contextual [IsGLB, IsGreatest, upperBounds, lowerBounds, inf_le]

lemma isGLB_inf_id {s : Finset α} : IsGLB s (s.inf id) := by simpa using isGLB_inf (f := id)
#print axioms isGLB_inf_id

theorem inf_le_of_le {b : β} (hb : b ∈ s) (h : f b ≤ a) : s.inf f ≤ a := (inf_le hb).trans h
#print axioms inf_le_of_le

theorem inf_union [DecidableEq β] : (s₁ ∪ s₂).inf f = s₁.inf f ⊓ s₂.inf f :=
#print axioms inf_union
  eq_of_forall_le_iff fun c ↦ by simp [or_imp, forall_and]

theorem inf_const (h : s.Nonempty) (c : α) : (s.inf fun _ => c) = c := @sup_const αᵒᵈ _ _ _ _ h _
#print axioms inf_const

@[simp] theorem inf_top (s : Finset β) : (s.inf fun _ => ⊤) = (⊤ : α) := @sup_bot αᵒᵈ _ _ _ _

theorem inf_ite (p : β → Prop) [DecidablePred p] :
#print axioms inf_ite
    (s.inf fun i ↦ ite (p i) (f i) (g i)) = (s.filter p).inf f ⊓ (s.filter fun i ↦ ¬ p i).inf g :=
  fold_ite _

@[gcongr]
theorem inf_mono_fun {g : β → α} (h : ∀ b ∈ s, f b ≤ g b) : s.inf f ≤ s.inf g :=
#print axioms inf_mono_fun
  Finset.le_inf fun b hb => le_trans (inf_le hb) (h b hb)

@[gcongr]
theorem inf_mono (h : s₁ ⊆ s₂) : s₂.inf f ≤ s₁.inf f :=
#print axioms inf_mono
  Finset.le_inf (fun _ hb => inf_le (h hb))

protected theorem inf_comm (s : Finset β) (t : Finset γ) (f : β → γ → α) :
#print axioms inf_comm
    (s.inf fun b => t.inf (f b)) = t.inf fun c => s.inf fun b => f b c :=
  @Finset.sup_comm αᵒᵈ _ _ _ _ _ _ _

theorem inf_attach (s : Finset β) (f : β → α) : (s.attach.inf fun x => f x) = s.inf f :=
#print axioms inf_attach
  @sup_attach αᵒᵈ _ _ _ _ _

@[simp]
theorem inf_erase_top [DecidableEq α] (s : Finset α) : (s.erase ⊤).inf id = s.inf id :=
#print axioms inf_erase_top
  @sup_erase_bot αᵒᵈ _ _ _ _

theorem comp_inf_eq_inf_comp [SemilatticeInf γ] [OrderTop γ] {s : Finset β} {f : β → α} (g : α → γ)
#print axioms comp_inf_eq_inf_comp
    (g_inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y) (top : g ⊤ = ⊤) : g (s.inf f) = s.inf (g ∘ f) :=
  @comp_sup_eq_sup_comp αᵒᵈ _ γᵒᵈ _ _ _ _ _ _ _ g_inf top

/-- Computing `inf` in a subtype (closed under `inf`) is the same as computing it in `α`. -/
theorem inf_coe {P : α → Prop} {Ptop : P ⊤} {Pinf : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y)} (t : Finset β)
#print axioms inf_coe
    (f : β → { x : α // P x }) :
    (@inf { x // P x } _ (Subtype.semilatticeInf Pinf) (Subtype.orderTop Ptop) t f : α) =
      t.inf fun x => ↑(f x) :=
  @sup_coe αᵒᵈ _ _ _ _ Ptop Pinf t f

theorem _root_.List.foldr_inf_eq_inf_toFinset [DecidableEq α] (l : List α) :
#print axioms _root_.List.foldr_inf_eq_inf_toFinset
    l.foldr (· ⊓ ·) ⊤ = l.toFinset.inf id := by
  rw [← coe_fold_r, ← Multiset.fold_dedup_idem, inf_def, ← List.toFinset_coe, toFinset_val,
    Multiset.map_id]
  rfl

theorem inf_induction {p : α → Prop} (ht : p ⊤) (hp : ∀ a₁, p a₁ → ∀ a₂, p a₂ → p (a₁ ⊓ a₂))
#print axioms inf_induction
    (hs : ∀ b ∈ s, p (f b)) : p (s.inf f) :=
  @sup_induction αᵒᵈ _ _ _ _ _ _ ht hp hs

theorem inf_mem (s : Set α) (w₁ : ⊤ ∈ s) (w₂ : ∀ᵉ (x ∈ s) (y ∈ s), x ⊓ y ∈ s)
#print axioms inf_mem
    {ι : Type*} (t : Finset ι) (p : ι → α) (h : ∀ i ∈ t, p i ∈ s) : t.inf p ∈ s :=
  @inf_induction _ _ _ _ _ _ (· ∈ s) w₁ w₂ h

@[simp]
protected theorem inf_eq_top_iff (f : β → α) (S : Finset β) : S.inf f = ⊤ ↔ ∀ s ∈ S, f s = ⊤ :=
#print axioms inf_eq_top_iff
  @Finset.sup_eq_bot_iff αᵒᵈ _ _ _ _ _

@[simp]
lemma inf_disjSum (s : Finset β) (t : Finset γ) (f : β ⊕ γ → α) :
#print axioms inf_disjSum
    (s.disjSum t).inf f = (s.inf fun x ↦ f (.inl x)) ⊓ (t.inf fun x ↦ f (.inr x)) :=
  congr(fold _ $(top_inf_eq _ |>.symm) _ _).trans (fold_disjSum _ _ _ _ _ _)

theorem inf_dite_pos_le (p : β → Prop) [DecidablePred p]
#print axioms inf_dite_pos_le
    {f : (b : β) → p b → α} {g : (b : β) → ¬p b → α} {b : β} (h₀ : b ∈ s) (h₁ : p b) :
    (s.inf fun i ↦ if h : p i then f i h else g i h) ≤ f b h₁ := by
  have : f b h₁ = (fun i ↦ if h : p i then f i h else g i h) b := by simp [h₁]
  rw [this]
  apply inf_le h₀

theorem inf_dite_neg_le (p : β → Prop) [DecidablePred p]
#print axioms inf_dite_neg_le
    {f : (b : β) → p b → α} {g : (b : β) → ¬p b → α} {b : β} (h₀ : b ∈ s) (h₁ : ¬p b) :
    (s.inf fun i ↦ if h : p i then f i h else g i h) ≤ g b h₁ := by
  have : g b h₁ = (fun i ↦ if h : p i then f i h else g i h) b := by simp [h₁]
  rw [this]
  apply inf_le h₀

end Inf

@[simp]
theorem toDual_sup [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → α) :
#print axioms toDual_sup
    toDual (s.sup f) = s.inf (toDual ∘ f) :=
  rfl

@[simp]
theorem toDual_inf [SemilatticeInf α] [OrderTop α] (s : Finset β) (f : β → α) :
#print axioms toDual_inf
    toDual (s.inf f) = s.sup (toDual ∘ f) :=
  rfl

@[simp]
theorem ofDual_sup [SemilatticeInf α] [OrderTop α] (s : Finset β) (f : β → αᵒᵈ) :
#print axioms ofDual_sup
    ofDual (s.sup f) = s.inf (ofDual ∘ f) :=
  rfl

@[simp]
theorem ofDual_inf [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → αᵒᵈ) :
#print axioms ofDual_inf
    ofDual (s.inf f) = s.sup (ofDual ∘ f) :=
  rfl

section DistribLattice

variable [DistribLattice α]

section OrderBot

variable [OrderBot α] {s : Finset ι} {t : Finset κ} {f : ι → α} {g : κ → α} {a : α}

theorem sup_inf_distrib_left (s : Finset ι) (f : ι → α) (a : α) :
#print axioms sup_inf_distrib_left
    a ⊓ s.sup f = s.sup fun i => a ⊓ f i := by
  induction s using Finset.cons_induction with
  | empty => simp_rw [Finset.sup_empty, inf_bot_eq]
  | cons _ _ _ h => rw [sup_cons, sup_cons, inf_sup_left, h]

theorem sup_inf_distrib_right (s : Finset ι) (f : ι → α) (a : α) :
#print axioms sup_inf_distrib_right
    s.sup f ⊓ a = s.sup fun i => f i ⊓ a := by
  rw [_root_.inf_comm, s.sup_inf_distrib_left]
  simp_rw [_root_.inf_comm]

protected theorem disjoint_sup_right : Disjoint a (s.sup f) ↔ ∀ ⦃i⦄, i ∈ s → Disjoint a (f i) := by
#print axioms disjoint_sup_right
  simp only [disjoint_iff, sup_inf_distrib_left, Finset.sup_eq_bot_iff]

protected theorem disjoint_sup_left : Disjoint (s.sup f) a ↔ ∀ ⦃i⦄, i ∈ s → Disjoint (f i) a := by
#print axioms disjoint_sup_left
  simp only [disjoint_iff, sup_inf_distrib_right, Finset.sup_eq_bot_iff]

end OrderBot

section OrderTop

variable [OrderTop α] {f : ι → α} {g : κ → α} {s : Finset ι} {t : Finset κ} {a : α}

theorem inf_sup_distrib_left (s : Finset ι) (f : ι → α) (a : α) :
#print axioms inf_sup_distrib_left
    a ⊔ s.inf f = s.inf fun i => a ⊔ f i :=
  @sup_inf_distrib_left αᵒᵈ _ _ _ _ _ _

theorem inf_sup_distrib_right (s : Finset ι) (f : ι → α) (a : α) :
#print axioms inf_sup_distrib_right
    s.inf f ⊔ a = s.inf fun i => f i ⊔ a :=
  @sup_inf_distrib_right αᵒᵈ _ _ _ _ _ _

protected theorem codisjoint_inf_right :
#print axioms codisjoint_inf_right
    Codisjoint a (s.inf f) ↔ ∀ ⦃i⦄, i ∈ s → Codisjoint a (f i) :=
  @Finset.disjoint_sup_right αᵒᵈ _ _ _ _ _ _

protected theorem codisjoint_inf_left :
#print axioms codisjoint_inf_left
    Codisjoint (s.inf f) a ↔ ∀ ⦃i⦄, i ∈ s → Codisjoint (f i) a :=
  @Finset.disjoint_sup_left αᵒᵈ _ _ _ _ _ _

end OrderTop

end DistribLattice

section BooleanAlgebra

variable [BooleanAlgebra α] {s : Finset ι}

theorem sup_sdiff_left (s : Finset ι) (f : ι → α) (a : α) :
#print axioms sup_sdiff_left
    (s.sup fun b => a \ f b) = a \ s.inf f := by
  induction s using Finset.cons_induction with
  | empty => rw [sup_empty, inf_empty, sdiff_top]
  | cons _ _ _ h => rw [sup_cons, inf_cons, h, sdiff_inf]

theorem inf_sdiff_left (hs : s.Nonempty) (f : ι → α) (a : α) :
#print axioms inf_sdiff_left
    (s.inf fun b => a \ f b) = a \ s.sup f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [sup_singleton, inf_singleton]
  | cons _ _ _ _ ih => rw [sup_cons, inf_cons, ih, sdiff_sup]

theorem inf_sdiff_right (hs : s.Nonempty) (f : ι → α) (a : α) :
#print axioms inf_sdiff_right
    (s.inf fun b => f b \ a) = s.inf f \ a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [inf_singleton, inf_singleton]
  | cons _ _ _ _ ih => rw [inf_cons, inf_cons, ih, inf_sdiff]

theorem inf_himp_right (s : Finset ι) (f : ι → α) (a : α) :
#print axioms inf_himp_right
    (s.inf fun b => f b ⇨ a) = s.sup f ⇨ a :=
  @sup_sdiff_left αᵒᵈ _ _ _ _ _

theorem sup_himp_right (hs : s.Nonempty) (f : ι → α) (a : α) :
#print axioms sup_himp_right
    (s.sup fun b => f b ⇨ a) = s.inf f ⇨ a :=
  @inf_sdiff_left αᵒᵈ _ _ _ hs _ _

theorem sup_himp_left (hs : s.Nonempty) (f : ι → α) (a : α) :
#print axioms sup_himp_left
    (s.sup fun b => a ⇨ f b) = a ⇨ s.sup f :=
  @inf_sdiff_right αᵒᵈ _ _ _ hs _ _

@[simp]
protected theorem compl_sup (s : Finset ι) (f : ι → α) : (s.sup f)ᶜ = s.inf fun i => (f i)ᶜ :=
#print axioms compl_sup
  map_finset_sup (OrderIso.compl α) _ _

@[simp]
protected theorem compl_inf (s : Finset ι) (f : ι → α) : (s.inf f)ᶜ = s.sup fun i => (f i)ᶜ :=
#print axioms compl_inf
  map_finset_inf (OrderIso.compl α) _ _

end BooleanAlgebra

section LinearOrder

variable [LinearOrder α]

section OrderBot

variable [OrderBot α] {s : Finset ι} {f : ι → α} {a : α}

theorem comp_sup_eq_sup_comp_of_is_total [SemilatticeSup β] [OrderBot β] (g : α → β)
#print axioms comp_sup_eq_sup_comp_of_is_total
    (mono_g : Monotone g) (bot : g ⊥ = ⊥) : g (s.sup f) = s.sup (g ∘ f) :=
  comp_sup_eq_sup_comp g mono_g.map_sup bot

@[simp]
protected theorem le_sup_iff (ha : ⊥ < a) : a ≤ s.sup f ↔ ∃ b ∈ s, a ≤ f b := by
#print axioms le_sup_iff
  apply Iff.intro
  · induction s using cons_induction with
    | empty => exact (absurd · (not_le_of_gt ha))
    | cons c t hc ih =>
      rw [sup_cons, le_sup_iff]
      exact fun
      | Or.inl h => ⟨c, mem_cons.2 (Or.inl rfl), h⟩
      | Or.inr h => let ⟨b, hb, hle⟩ := ih h; ⟨b, mem_cons.2 (Or.inr hb), hle⟩
  · exact fun ⟨b, hb, hle⟩ => le_trans hle (le_sup hb)

protected theorem sup_eq_top_iff {α : Type*} [LinearOrder α] [BoundedOrder α] [Nontrivial α]
#print axioms sup_eq_top_iff
    {s : Finset ι} {f : ι → α} : s.sup f = ⊤ ↔ ∃ b ∈ s, f b = ⊤ := by
  simp only [← top_le_iff]
  exact Finset.le_sup_iff bot_lt_top

protected theorem Nonempty.sup_eq_top_iff {α : Type*} [LinearOrder α] [BoundedOrder α]
#print axioms Nonempty.sup_eq_top_iff
    {s : Finset ι} {f : ι → α} (hs : s.Nonempty) : s.sup f = ⊤ ↔ ∃ b ∈ s, f b = ⊤ := by
  cases subsingleton_or_nontrivial α
  · simpa [Subsingleton.elim _ (⊤ : α)]
  · exact Finset.sup_eq_top_iff

@[simp]
protected theorem lt_sup_iff : a < s.sup f ↔ ∃ b ∈ s, a < f b := by
#print axioms lt_sup_iff
  apply Iff.intro
  · induction s using cons_induction with
    | empty => exact (absurd · not_lt_bot)
    | cons c t hc ih =>
      rw [sup_cons, lt_sup_iff]
      exact fun
      | Or.inl h => ⟨c, mem_cons.2 (Or.inl rfl), h⟩
      | Or.inr h => let ⟨b, hb, hlt⟩ := ih h; ⟨b, mem_cons.2 (Or.inr hb), hlt⟩
  · exact fun ⟨b, hb, hlt⟩ => lt_of_lt_of_le hlt (le_sup hb)

@[simp]
protected theorem sup_lt_iff (ha : ⊥ < a) : s.sup f < a ↔ ∀ b ∈ s, f b < a :=
#print axioms sup_lt_iff
  ⟨fun hs _ hb => lt_of_le_of_lt (le_sup hb) hs,
    Finset.cons_induction_on s (fun _ => ha) fun c t hc => by
      simpa only [sup_cons, sup_lt_iff, mem_cons, forall_eq_or_imp] using And.imp_right⟩

theorem sup_mem_of_nonempty (hs : s.Nonempty) : s.sup f ∈ f '' s := by
#print axioms sup_mem_of_nonempty
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.not_nonempty_empty] at hs
  | insert a s _ h =>
    rw [Finset.sup_insert (b := a) (s := s) (f := f)]
    cases s.eq_empty_or_nonempty with
    | inl hs => simp [hs]
    | inr hs =>
      simp only [Finset.coe_insert]
      rcases le_total (f a) (s.sup f) with (ha | ha)
      · rw [sup_eq_right.mpr ha]
        exact Set.image_mono (Set.subset_insert a s) (h hs)
      · rw [sup_eq_left.mpr ha]
        apply Set.mem_image_of_mem _ (Set.mem_insert a ↑s)

end OrderBot

section OrderTop

variable [OrderTop α] {s : Finset ι} {f : ι → α} {a : α}

theorem comp_inf_eq_inf_comp_of_is_total [SemilatticeInf β] [OrderTop β] (g : α → β)
#print axioms comp_inf_eq_inf_comp_of_is_total
    (mono_g : Monotone g) (top : g ⊤ = ⊤) : g (s.inf f) = s.inf (g ∘ f) :=
  comp_inf_eq_inf_comp g mono_g.map_inf top

@[simp]
protected theorem inf_le_iff (ha : a < ⊤) : s.inf f ≤ a ↔ ∃ b ∈ s, f b ≤ a :=
#print axioms inf_le_iff
  @Finset.le_sup_iff αᵒᵈ _ _ _ _ _ _ ha

protected theorem inf_eq_bot_iff {α : Type*} [LinearOrder α] [BoundedOrder α] [Nontrivial α]
#print axioms inf_eq_bot_iff
    {s : Finset ι} {f : ι → α} : s.inf f = ⊥ ↔ ∃ b ∈ s, f b = ⊥ :=
  Finset.sup_eq_top_iff (α := αᵒᵈ)

protected theorem Nonempty.inf_eq_bot_iff {α : Type*} [LinearOrder α] [BoundedOrder α]
#print axioms Nonempty.inf_eq_bot_iff
    {s : Finset ι} {f : ι → α} (h : s.Nonempty) : s.inf f = ⊥ ↔ ∃ b ∈ s, f b = ⊥ :=
  h.sup_eq_top_iff (α := αᵒᵈ)

@[simp]
protected theorem inf_lt_iff : s.inf f < a ↔ ∃ b ∈ s, f b < a :=
#print axioms inf_lt_iff
  @Finset.lt_sup_iff αᵒᵈ _ _ _ _ _ _

@[simp]
protected theorem lt_inf_iff (ha : a < ⊤) : a < s.inf f ↔ ∀ b ∈ s, a < f b :=
#print axioms lt_inf_iff
  @Finset.sup_lt_iff αᵒᵈ _ _ _ _ _ _ ha

end OrderTop

end LinearOrder

theorem inf_eq_iInf [CompleteLattice β] (s : Finset α) (f : α → β) : s.inf f = ⨅ a ∈ s, f a :=
#print axioms inf_eq_iInf
  sup_eq_iSup (β := βᵒᵈ) ..

theorem inf_id_eq_sInf [CompleteLattice α] (s : Finset α) : s.inf id = sInf s :=
#print axioms inf_id_eq_sInf
  sup_id_eq_sSup (α := αᵒᵈ) _

theorem inf_id_set_eq_sInter (s : Finset (Set α)) : s.inf id = ⋂₀ ↑s :=
#print axioms inf_id_set_eq_sInter
  inf_id_eq_sInf _

@[simp]
theorem inf_set_eq_iInter (s : Finset α) (f : α → Set β) : s.inf f = ⋂ x ∈ s, f x :=
#print axioms inf_set_eq_iInter
  inf_eq_iInf _ _

theorem inf_eq_sInf_image [CompleteLattice β] (s : Finset α) (f : α → β) :
#print axioms inf_eq_sInf_image
    s.inf f = sInf (f '' s) :=
  sup_eq_sSup_image (β := βᵒᵈ) ..

theorem exists_inf_le [SemilatticeInf β] [OrderTop β] [WellFoundedLT β] (f : α → β) :
#print axioms exists_inf_le
    ∃ t : Finset α, ∀ a, t.inf f ≤ f a :=
  exists_sup_ge (β := βᵒᵈ) _

theorem exists_inf_eq_iInf [CompleteLattice β] [WellFoundedLT β] (f : α → β) :
#print axioms exists_inf_eq_iInf
    ∃ t : Finset α, t.inf f = ⨅ a, f a :=
  exists_sup_eq_iSup (β := βᵒᵈ) _

section Sup'

variable [SemilatticeSup α]

theorem sup_of_mem {s : Finset β} (f : β → α) {b : β} (h : b ∈ s) :
#print axioms sup_of_mem
    ∃ a : α, s.sup ((↑) ∘ f : β → WithBot α) = ↑a :=
  (WithBot.le_iff_forall.1 (le_sup (α := WithBot α) h) (f b) rfl).imp fun _ ↦ And.left

/-- Given nonempty finset `s` then `s.sup' H f` is the supremum of its image under `f` in (possibly
unbounded) join-semilattice `α`, where `H` is a proof of nonemptiness. If `α` has a bottom element
you may instead use `Finset.sup` which does not require `s` nonempty. -/
def sup' (s : Finset β) (H : s.Nonempty) (f : β → α) : α :=
  WithBot.unbot (s.sup ((↑) ∘ f)) (by simpa using H)

variable {s : Finset β} (H : s.Nonempty) (f : β → α)

@[simp]
theorem coe_sup' : ((s.sup' H f : α) : WithBot α) = s.sup ((↑) ∘ f) := by
#print axioms coe_sup
  rw [sup', WithBot.coe_unbot]

@[simp]
theorem sup'_cons {b : β} {hb : b ∉ s} :
#print axioms sup'_cons
    (cons b s hb).sup' (cons_nonempty hb) f = f b ⊔ s.sup' H f := by
  rw [← WithBot.coe_eq_coe]
  simp [WithBot.coe_sup]

@[simp]
theorem sup'_insert [DecidableEq β] {b : β} :
#print axioms sup'_insert
    (insert b s).sup' (insert_nonempty _ _) f = f b ⊔ s.sup' H f := by
  rw [← WithBot.coe_eq_coe]
  simp [WithBot.coe_sup]

@[simp]
theorem sup'_singleton {b : β} : ({b} : Finset β).sup' (singleton_nonempty _) f = f b :=
#print axioms sup'_singleton
  rfl

@[simp]
theorem sup'_le_iff {a : α} : s.sup' H f ≤ a ↔ ∀ b ∈ s, f b ≤ a := by
#print axioms sup'_le_iff
  simp_rw [← @WithBot.coe_le_coe α, coe_sup', Finset.sup_le_iff]; rfl

alias ⟨_, sup'_le⟩ := sup'_le_iff

theorem le_sup' {b : β} (h : b ∈ s) : f b ≤ s.sup' ⟨b, h⟩ f :=
#print axioms le_sup
  (sup'_le_iff ⟨b, h⟩ f).1 le_rfl b h

set_option linter.docPrime false in
theorem isLUB_sup' {s : Finset α} (hs : s.Nonempty) : IsLUB s (sup' s hs id) :=
#print axioms isLUB_sup
  ⟨fun x h => id_eq x ▸ le_sup' id h, fun _ h => Finset.sup'_le hs id h⟩

theorem le_sup'_of_le {a : α} {b : β} (hb : b ∈ s) (h : a ≤ f b) : a ≤ s.sup' ⟨b, hb⟩ f :=
#print axioms le_sup'_of_le
  h.trans <| le_sup' _ hb

lemma sup'_eq_of_forall {a : α} (h : ∀ b ∈ s, f b = a) : s.sup' H f = a :=
#print axioms sup'_eq_of_forall
  le_antisymm (sup'_le _ _ (fun _ hb ↦ (h _ hb).le))
    (le_sup'_of_le _ H.choose_spec (h _ H.choose_spec).ge)

@[simp]
theorem sup'_const (a : α) : s.sup' H (fun _ => a) = a :=
#print axioms sup'_const
  sup'_eq_of_forall H (fun _ ↦ a) fun _ ↦ congrFun rfl

theorem sup'_union [DecidableEq β] {s₁ s₂ : Finset β} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
#print axioms sup'_union
    (f : β → α) :
    (s₁ ∪ s₂).sup' (h₁.mono subset_union_left) f = s₁.sup' h₁ f ⊔ s₂.sup' h₂ f :=
  eq_of_forall_ge_iff fun a => by simp [or_imp, forall_and]

protected theorem sup'_comm {t : Finset γ} (hs : s.Nonempty) (ht : t.Nonempty) (f : β → γ → α) :
#print axioms sup'_comm
    (s.sup' hs fun b => t.sup' ht (f b)) = t.sup' ht fun c => s.sup' hs fun b => f b c :=
  eq_of_forall_ge_iff fun a => by simpa using forall₂_swap

theorem sup'_induction {p : α → Prop} (hp : ∀ a₁, p a₁ → ∀ a₂, p a₂ → p (a₁ ⊔ a₂))
#print axioms sup'_induction
    (hs : ∀ b ∈ s, p (f b)) : p (s.sup' H f) := by
  change @WithBot.recBotCoe α (fun _ => Prop) True p ↑(s.sup' H f)
  rw [coe_sup']
  refine sup_induction trivial (fun a₁ h₁ a₂ h₂ ↦ ?_) hs
  match a₁, a₂ with
  | ⊥, _ => rwa [bot_sup_eq]
  | (a₁ : α), ⊥ => rwa [sup_bot_eq]
  | (a₁ : α), (a₂ : α) => exact hp a₁ h₁ a₂ h₂

theorem sup'_mem (s : Set α) (w : ∀ᵉ (x ∈ s) (y ∈ s), x ⊔ y ∈ s) {ι : Type*}
#print axioms sup'_mem
    (t : Finset ι) (H : t.Nonempty) (p : ι → α) (h : ∀ i ∈ t, p i ∈ s) : t.sup' H p ∈ s :=
  sup'_induction H p w h

@[congr]
theorem sup'_congr {t : Finset β} {f g : β → α} (h₁ : s = t) (h₂ : ∀ x ∈ s, f x = g x) :
#print axioms sup'_congr
    s.sup' H f = t.sup' (h₁ ▸ H) g := by
  subst s
  refine eq_of_forall_ge_iff fun c => ?_
  simp +contextual only [sup'_le_iff, h₂]

theorem comp_sup'_eq_sup'_comp [SemilatticeSup γ] {s : Finset β} (H : s.Nonempty) {f : β → α}
#print axioms comp_sup'_eq_sup'_comp
    (g : α → γ) (g_sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y) : g (s.sup' H f) = s.sup' H (g ∘ f) := by
  refine H.cons_induction ?_ ?_ <;> intros <;> simp [*]

@[simp]
theorem _root_.map_finset_sup' [SemilatticeSup β] [FunLike F α β] [SupHomClass F α β]
#print axioms _root_.map_finset_sup
    (f : F) {s : Finset ι} (hs) (g : ι → α) :
    f (s.sup' hs g) = s.sup' hs (f ∘ g) := by
  refine hs.cons_induction ?_ ?_ <;> intros <;> simp [*]

/-- To rewrite from right to left, use `Finset.sup'_comp_eq_image`. -/
@[simp]
theorem sup'_image [DecidableEq β] {s : Finset γ} {f : γ → β} (hs : (s.image f).Nonempty)
#print axioms sup'_image
    (g : β → α) :
    (s.image f).sup' hs g = s.sup' hs.of_image (g ∘ f) := by
  rw [← WithBot.coe_eq_coe]; simp only [coe_sup', sup_image]; rfl

/-- A version of `Finset.sup'_image` with LHS and RHS reversed.
Also, this lemma assumes that `s` is nonempty instead of assuming that its image is nonempty. -/
lemma sup'_comp_eq_image [DecidableEq β] {s : Finset γ} {f : γ → β} (hs : s.Nonempty) (g : β → α) :
#print axioms sup'_comp_eq_image
    s.sup' hs (g ∘ f) = (s.image f).sup' (hs.image f) g :=
  .symm <| sup'_image _ _

/-- To rewrite from right to left, use `Finset.sup'_comp_eq_map`. -/
@[simp]
theorem sup'_map {s : Finset γ} {f : γ ↪ β} (g : β → α) (hs : (s.map f).Nonempty) :
#print axioms sup'_map
    (s.map f).sup' hs g = s.sup' (map_nonempty.1 hs) (g ∘ f) := by
  rw [← WithBot.coe_eq_coe, coe_sup', sup_map, coe_sup']
  rfl

/-- A version of `Finset.sup'_map` with LHS and RHS reversed.
Also, this lemma assumes that `s` is nonempty instead of assuming that its image is nonempty. -/
lemma sup'_comp_eq_map {s : Finset γ} {f : γ ↪ β} (g : β → α) (hs : s.Nonempty) :
#print axioms sup'_comp_eq_map
    s.sup' hs (g ∘ f) = (s.map f).sup' (map_nonempty.2 hs) g :=
  .symm <| sup'_map _ _


@[gcongr]
theorem sup'_mono {s₁ s₂ : Finset β} (h : s₁ ⊆ s₂) (h₁ : s₁.Nonempty) :
#print axioms sup'_mono
    s₁.sup' h₁ f ≤ s₂.sup' (h₁.mono h) f :=
  Finset.sup'_le h₁ _ (fun _ hb => le_sup' _ (h hb))

@[gcongr]
lemma sup'_mono_fun {hs : s.Nonempty} {f g : β → α} (h : ∀ b ∈ s, f b ≤ g b) :
#print axioms sup'_mono_fun
    s.sup' hs f ≤ s.sup' hs g := sup'_le _ _ fun b hb ↦ (h b hb).trans (le_sup' _ hb)

end Sup'

section Inf'

variable [SemilatticeInf α]

theorem inf_of_mem {s : Finset β} (f : β → α) {b : β} (h : b ∈ s) :
#print axioms inf_of_mem
    ∃ a : α, s.inf ((↑) ∘ f : β → WithTop α) = ↑a :=
  @sup_of_mem αᵒᵈ _ _ _ f _ h

/-- Given nonempty finset `s` then `s.inf' H f` is the infimum of its image under `f` in (possibly
unbounded) meet-semilattice `α`, where `H` is a proof of nonemptiness. If `α` has a top element you
may instead use `Finset.inf` which does not require `s` nonempty. -/
def inf' (s : Finset β) (H : s.Nonempty) (f : β → α) : α :=
  WithTop.untop (s.inf ((↑) ∘ f)) (by simpa using H)

variable {s : Finset β} (H : s.Nonempty) (f : β → α)

@[simp]
theorem coe_inf' : ((s.inf' H f : α) : WithTop α) = s.inf ((↑) ∘ f) :=
#print axioms coe_inf
  @coe_sup' αᵒᵈ _ _ _ H f

@[simp]
theorem inf'_cons {b : β} {hb : b ∉ s} :
#print axioms inf'_cons
    (cons b s hb).inf' (cons_nonempty hb) f = f b ⊓ s.inf' H f :=
  @sup'_cons αᵒᵈ _ _ _ H f _ _

@[simp]
theorem inf'_insert [DecidableEq β] {b : β} :
#print axioms inf'_insert
    (insert b s).inf' (insert_nonempty _ _) f = f b ⊓ s.inf' H f :=
  @sup'_insert αᵒᵈ _ _ _ H f _ _

@[simp]
theorem inf'_singleton {b : β} : ({b} : Finset β).inf' (singleton_nonempty _) f = f b :=
#print axioms inf'_singleton
  rfl

@[simp]
theorem le_inf'_iff {a : α} : a ≤ s.inf' H f ↔ ∀ b ∈ s, a ≤ f b :=
#print axioms le_inf'_iff
  sup'_le_iff (α := αᵒᵈ) H f

theorem le_inf' {a : α} (hs : ∀ b ∈ s, a ≤ f b) : a ≤ s.inf' H f :=
#print axioms le_inf
  sup'_le (α := αᵒᵈ) H f hs

theorem inf'_le {b : β} (h : b ∈ s) : s.inf' ⟨b, h⟩ f ≤ f b :=
#print axioms inf'_le
  le_sup' (α := αᵒᵈ) f h

set_option linter.docPrime false in
theorem isGLB_inf' {s : Finset α} (hs : s.Nonempty) : IsGLB s (inf' s hs id) :=
#print axioms isGLB_inf
  ⟨fun x h => id_eq x ▸ inf'_le id h, fun _ h => Finset.le_inf' hs id h⟩

theorem inf'_le_of_le {a : α} {b : β} (hb : b ∈ s) (h : f b ≤ a) :
#print axioms inf'_le_of_le
    s.inf' ⟨b, hb⟩ f ≤ a := (inf'_le _ hb).trans h

lemma inf'_eq_of_forall {a : α} (h : ∀ b ∈ s, f b = a) : s.inf' H f = a :=
#print axioms inf'_eq_of_forall
  sup'_eq_of_forall (α := αᵒᵈ) H f h

@[simp]
theorem inf'_const (a : α) : (s.inf' H fun _ => a) = a :=
#print axioms inf'_const
  sup'_const (α := αᵒᵈ) H a

theorem inf'_union [DecidableEq β] {s₁ s₂ : Finset β} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
#print axioms inf'_union
    (f : β → α) :
    (s₁ ∪ s₂).inf' (h₁.mono subset_union_left) f = s₁.inf' h₁ f ⊓ s₂.inf' h₂ f :=
  @sup'_union αᵒᵈ _ _ _ _ _ h₁ h₂ _

protected theorem inf'_comm {t : Finset γ} (hs : s.Nonempty) (ht : t.Nonempty) (f : β → γ → α) :
#print axioms inf'_comm
    (s.inf' hs fun b => t.inf' ht (f b)) = t.inf' ht fun c => s.inf' hs fun b => f b c :=
  @Finset.sup'_comm αᵒᵈ _ _ _ _ _ hs ht _

theorem comp_inf'_eq_inf'_comp [SemilatticeInf γ] {s : Finset β} (H : s.Nonempty) {f : β → α}
#print axioms comp_inf'_eq_inf'_comp
    (g : α → γ) (g_inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y) : g (s.inf' H f) = s.inf' H (g ∘ f) :=
  comp_sup'_eq_sup'_comp (α := αᵒᵈ) (γ := γᵒᵈ) H g g_inf

theorem inf'_induction {p : α → Prop} (hp : ∀ a₁, p a₁ → ∀ a₂, p a₂ → p (a₁ ⊓ a₂))
#print axioms inf'_induction
    (hs : ∀ b ∈ s, p (f b)) : p (s.inf' H f) :=
  sup'_induction (α := αᵒᵈ) H f hp hs

theorem inf'_mem (s : Set α) (w : ∀ᵉ (x ∈ s) (y ∈ s), x ⊓ y ∈ s) {ι : Type*}
#print axioms inf'_mem
    (t : Finset ι) (H : t.Nonempty) (p : ι → α) (h : ∀ i ∈ t, p i ∈ s) : t.inf' H p ∈ s :=
  inf'_induction H p w h

@[congr]
theorem inf'_congr {t : Finset β} {f g : β → α} (h₁ : s = t) (h₂ : ∀ x ∈ s, f x = g x) :
#print axioms inf'_congr
    s.inf' H f = t.inf' (h₁ ▸ H) g :=
  sup'_congr (α := αᵒᵈ) H h₁ h₂

@[simp]
theorem _root_.map_finset_inf' [SemilatticeInf β] [FunLike F α β] [InfHomClass F α β]
#print axioms _root_.map_finset_inf
    (f : F) {s : Finset ι} (hs) (g : ι → α) :
    f (s.inf' hs g) = s.inf' hs (f ∘ g) := by
  refine hs.cons_induction ?_ ?_ <;> intros <;> simp [*]

/-- To rewrite from right to left, use `Finset.inf'_comp_eq_image`. -/
@[simp]
theorem inf'_image [DecidableEq β] {s : Finset γ} {f : γ → β} (hs : (s.image f).Nonempty)
#print axioms inf'_image
    (g : β → α) :
    (s.image f).inf' hs g = s.inf' hs.of_image (g ∘ f) :=
  @sup'_image αᵒᵈ _ _ _ _ _ _ hs _

/-- A version of `Finset.inf'_image` with LHS and RHS reversed.
Also, this lemma assumes that `s` is nonempty instead of assuming that its image is nonempty. -/
lemma inf'_comp_eq_image [DecidableEq β] {s : Finset γ} {f : γ → β} (hs : s.Nonempty) (g : β → α) :
#print axioms inf'_comp_eq_image
    s.inf' hs (g ∘ f) = (s.image f).inf' (hs.image f) g :=
  sup'_comp_eq_image (α := αᵒᵈ) hs g

/-- To rewrite from right to left, use `Finset.inf'_comp_eq_map`. -/
@[simp]
theorem inf'_map {s : Finset γ} {f : γ ↪ β} (g : β → α) (hs : (s.map f).Nonempty) :
#print axioms inf'_map
    (s.map f).inf' hs g = s.inf' (map_nonempty.1 hs) (g ∘ f) :=
  sup'_map (α := αᵒᵈ) _ hs

/-- A version of `Finset.inf'_map` with LHS and RHS reversed.
Also, this lemma assumes that `s` is nonempty instead of assuming that its image is nonempty. -/
lemma inf'_comp_eq_map {s : Finset γ} {f : γ ↪ β} (g : β → α) (hs : s.Nonempty) :
#print axioms inf'_comp_eq_map
    s.inf' hs (g ∘ f) = (s.map f).inf' (map_nonempty.2 hs) g :=
  sup'_comp_eq_map (α := αᵒᵈ) g hs

@[gcongr]
theorem inf'_mono {s₁ s₂ : Finset β} (h : s₁ ⊆ s₂) (h₁ : s₁.Nonempty) :
#print axioms inf'_mono
    s₂.inf' (h₁.mono h) f ≤ s₁.inf' h₁ f :=
  Finset.le_inf' h₁ _ (fun _ hb => inf'_le _ (h hb))

end Inf'

section Sup

variable [SemilatticeSup α] [OrderBot α]

theorem sup'_eq_sup {s : Finset β} (H : s.Nonempty) (f : β → α) : s.sup' H f = s.sup f :=
#print axioms sup'_eq_sup
  le_antisymm (sup'_le H f fun _ => le_sup) (Finset.sup_le fun _ => le_sup' f)

theorem coe_sup_of_nonempty {s : Finset β} (h : s.Nonempty) (f : β → α) :
#print axioms coe_sup_of_nonempty
    (↑(s.sup f) : WithBot α) = s.sup ((↑) ∘ f) := by simp only [← sup'_eq_sup h, coe_sup' h]

end Sup

section Inf

variable [SemilatticeInf α] [OrderTop α]

theorem inf'_eq_inf {s : Finset β} (H : s.Nonempty) (f : β → α) : s.inf' H f = s.inf f :=
#print axioms inf'_eq_inf
  sup'_eq_sup (α := αᵒᵈ) H f

theorem coe_inf_of_nonempty {s : Finset β} (h : s.Nonempty) (f : β → α) :
#print axioms coe_inf_of_nonempty
    (↑(s.inf f) : WithTop α) = s.inf ((↑) ∘ f) :=
  coe_sup_of_nonempty (α := αᵒᵈ) h f

end Inf

@[simp]
protected theorem sup_apply {C : β → Type*} [∀ b : β, SemilatticeSup (C b)]
#print axioms sup_apply
    [∀ b : β, OrderBot (C b)] (s : Finset α) (f : α → ∀ b : β, C b) (b : β) :
    s.sup f b = s.sup fun a => f a b :=
  comp_sup_eq_sup_comp (fun x : ∀ b : β, C b => x b) (fun _ _ => rfl) rfl

@[simp]
protected theorem inf_apply {C : β → Type*} [∀ b : β, SemilatticeInf (C b)]
#print axioms inf_apply
    [∀ b : β, OrderTop (C b)] (s : Finset α) (f : α → ∀ b : β, C b) (b : β) :
    s.inf f b = s.inf fun a => f a b :=
  Finset.sup_apply (C := fun b => (C b)ᵒᵈ) s f b

@[simp]
protected theorem sup'_apply {C : β → Type*} [∀ b : β, SemilatticeSup (C b)]
#print axioms sup'_apply
    {s : Finset α} (H : s.Nonempty) (f : α → ∀ b : β, C b) (b : β) :
    s.sup' H f b = s.sup' H fun a => f a b :=
  comp_sup'_eq_sup'_comp H (fun x : ∀ b : β, C b => x b) fun _ _ => rfl

@[simp]
protected theorem inf'_apply {C : β → Type*} [∀ b : β, SemilatticeInf (C b)]
#print axioms inf'_apply
    {s : Finset α} (H : s.Nonempty) (f : α → ∀ b : β, C b) (b : β) :
    s.inf' H f b = s.inf' H fun a => f a b :=
  Finset.sup'_apply (C := fun b => (C b)ᵒᵈ) H f b

@[simp]
theorem toDual_sup' [SemilatticeSup α] {s : Finset ι} (hs : s.Nonempty) (f : ι → α) :
#print axioms toDual_sup
    toDual (s.sup' hs f) = s.inf' hs (toDual ∘ f) :=
  rfl

@[simp]
theorem toDual_inf' [SemilatticeInf α] {s : Finset ι} (hs : s.Nonempty) (f : ι → α) :
#print axioms toDual_inf
    toDual (s.inf' hs f) = s.sup' hs (toDual ∘ f) :=
  rfl

@[simp]
theorem ofDual_sup' [SemilatticeInf α] {s : Finset ι} (hs : s.Nonempty) (f : ι → αᵒᵈ) :
#print axioms ofDual_sup
    ofDual (s.sup' hs f) = s.inf' hs (ofDual ∘ f) :=
  rfl

@[simp]
theorem ofDual_inf' [SemilatticeSup α] {s : Finset ι} (hs : s.Nonempty) (f : ι → αᵒᵈ) :
#print axioms ofDual_inf
    ofDual (s.inf' hs f) = s.sup' hs (ofDual ∘ f) :=
  rfl

section DistribLattice
variable [DistribLattice α] {s : Finset ι} {t : Finset κ} (hs : s.Nonempty) (ht : t.Nonempty)
  {f : ι → α} {g : κ → α} {a : α}

theorem sup'_inf_distrib_left (f : ι → α) (a : α) :
#print axioms sup'_inf_distrib_left
    a ⊓ s.sup' hs f = s.sup' hs fun i ↦ a ⊓ f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ hs ih => simp_rw [sup'_cons hs, inf_sup_left, ih]

theorem sup'_inf_distrib_right (f : ι → α) (a : α) :
#print axioms sup'_inf_distrib_right
    s.sup' hs f ⊓ a = s.sup' hs fun i => f i ⊓ a := by
  rw [inf_comm, sup'_inf_distrib_left]; simp_rw [inf_comm]

theorem inf'_sup_distrib_left (f : ι → α) (a : α) : a ⊔ s.inf' hs f = s.inf' hs fun i => a ⊔ f i :=
#print axioms inf'_sup_distrib_left
  @sup'_inf_distrib_left αᵒᵈ _ _ _ hs _ _

theorem inf'_sup_distrib_right (f : ι → α) (a : α) : s.inf' hs f ⊔ a = s.inf' hs fun i => f i ⊔ a :=
#print axioms inf'_sup_distrib_right
  @sup'_inf_distrib_right αᵒᵈ _ _ _ hs _ _

end DistribLattice

section LinearOrder

variable [LinearOrder α] {s : Finset ι} (H : s.Nonempty) {f : ι → α} {a : α}

theorem comp_sup_eq_sup_comp_of_nonempty [OrderBot α] [SemilatticeSup β] [OrderBot β]
#print axioms comp_sup_eq_sup_comp_of_nonempty
    {g : α → β} (mono_g : Monotone g) (H : s.Nonempty) : g (s.sup f) = s.sup (g ∘ f) := by
  rw [← Finset.sup'_eq_sup H, ← Finset.sup'_eq_sup H]
  exact Finset.comp_sup'_eq_sup'_comp H g (fun x y ↦ Monotone.map_sup mono_g x y)

@[simp]
theorem le_sup'_iff : a ≤ s.sup' H f ↔ ∃ b ∈ s, a ≤ f b := by
#print axioms le_sup'_iff
  rw [← WithBot.coe_le_coe, coe_sup', Finset.le_sup_iff (WithBot.bot_lt_coe a)]
  exact exists_congr (fun _ => and_congr_right' WithBot.coe_le_coe)

@[simp]
theorem lt_sup'_iff : a < s.sup' H f ↔ ∃ b ∈ s, a < f b := by
#print axioms lt_sup'_iff
  rw [← WithBot.coe_lt_coe, coe_sup', Finset.lt_sup_iff]
  exact exists_congr (fun _ => and_congr_right' WithBot.coe_lt_coe)

@[simp]
theorem sup'_lt_iff : s.sup' H f < a ↔ ∀ i ∈ s, f i < a := by
#print axioms sup'_lt_iff
  rw [← WithBot.coe_lt_coe, coe_sup', Finset.sup_lt_iff (WithBot.bot_lt_coe a)]
  exact forall₂_congr (fun _ _ => WithBot.coe_lt_coe)

@[simp]
theorem inf'_le_iff : s.inf' H f ≤ a ↔ ∃ i ∈ s, f i ≤ a :=
#print axioms inf'_le_iff
  le_sup'_iff (α := αᵒᵈ) H

@[simp]
theorem inf'_lt_iff : s.inf' H f < a ↔ ∃ i ∈ s, f i < a :=
#print axioms inf'_lt_iff
  lt_sup'_iff (α := αᵒᵈ) H

@[simp]
theorem lt_inf'_iff : a < s.inf' H f ↔ ∀ i ∈ s, a < f i :=
#print axioms lt_inf'_iff
  sup'_lt_iff (α := αᵒᵈ) H

theorem exists_mem_eq_sup' (f : ι → α) : ∃ i, i ∈ s ∧ s.sup' H f = f i := by
#print axioms exists_mem_eq_sup
  induction H using Finset.Nonempty.cons_induction with
  | singleton c => exact ⟨c, mem_singleton_self c, rfl⟩
  | cons c s hcs hs ih =>
    rcases ih with ⟨b, hb, h'⟩
    rw [sup'_cons hs, h']
    cases le_total (f b) (f c) with
    | inl h => exact ⟨c, mem_cons.2 (Or.inl rfl), sup_eq_left.2 h⟩
    | inr h => exact ⟨b, mem_cons.2 (Or.inr hb), sup_eq_right.2 h⟩

theorem exists_mem_eq_inf' (f : ι → α) : ∃ i, i ∈ s ∧ s.inf' H f = f i :=
#print axioms exists_mem_eq_inf
  exists_mem_eq_sup' (α := αᵒᵈ) H f

theorem exists_mem_eq_sup [OrderBot α] (s : Finset ι) (h : s.Nonempty) (f : ι → α) :
#print axioms exists_mem_eq_sup
    ∃ i, i ∈ s ∧ s.sup f = f i :=
  sup'_eq_sup h f ▸ exists_mem_eq_sup' h f

theorem exists_mem_eq_inf [OrderTop α] (s : Finset ι) (h : s.Nonempty) (f : ι → α) :
#print axioms exists_mem_eq_inf
    ∃ i, i ∈ s ∧ s.inf f = f i :=
  exists_mem_eq_sup (α := αᵒᵈ) s h f

end LinearOrder

end Finset

namespace Multiset

theorem map_finset_sup [DecidableEq α] [DecidableEq β] (s : Finset γ) (f : γ → Multiset β)
#print axioms map_finset_sup
    (g : β → α) (hg : Function.Injective g) : map g (s.sup f) = s.sup (map g ∘ f) :=
  Finset.comp_sup_eq_sup_comp _ (fun _ _ => map_union hg) (map_zero _)

theorem count_finset_sup [DecidableEq β] (s : Finset α) (f : α → Multiset β) (b : β) :
#print axioms count_finset_sup
    count b (s.sup f) = s.sup fun a => count b (f a) := by
  letI := Classical.decEq α
  refine s.induction ?_ ?_
  · exact count_zero _
  · intro i s _ ih
    rw [Finset.sup_insert, sup_eq_union, count_union, Finset.sup_insert, ih]

theorem mem_sup {α β} [DecidableEq β] {s : Finset α} {f : α → Multiset β} {x : β} :
#print axioms mem_sup
    x ∈ s.sup f ↔ ∃ v ∈ s, x ∈ f v := by
  induction s using Finset.cons_induction <;> simp [*]

end Multiset

namespace Finset
variable [DecidableEq α] {s : Finset ι} {f : ι → Finset α} {a : α}

set_option linter.docPrime false in
@[simp] lemma mem_sup' (hs) : a ∈ s.sup' hs f ↔ ∃ i ∈ s, a ∈ f i := by
  induction hs using Nonempty.cons_induction <;> simp [*]

set_option linter.docPrime false in
@[simp] lemma mem_inf' (hs) : a ∈ s.inf' hs f ↔ ∀ i ∈ s, a ∈ f i := by
  induction hs using Nonempty.cons_induction <;> simp [*]

@[simp] lemma mem_sup : a ∈ s.sup f ↔ ∃ i ∈ s, a ∈ f i := by
  induction s using cons_induction <;> simp [*]

@[simp]
theorem sup_singleton_apply (s : Finset β) (f : β → α) :
#print axioms sup_singleton_apply
    (s.sup fun b => {f b}) = s.image f := by
  ext a
  rw [mem_sup, mem_image]
  simp only [mem_singleton, eq_comm]

@[simp]
theorem sup_singleton_eq_self (s : Finset α) : s.sup singleton = s :=
#print axioms sup_singleton_eq_self
  (s.sup_singleton_apply _).trans image_id

end Finset

#print axioms sup
#print axioms sup_def
#print axioms sup_empty
#print axioms sup_cons
#print axioms sup_insert
#print axioms sup_image
#print axioms sup_map
#print axioms sup_singleton
#print axioms sup_sup
#print axioms sup_congr
#print axioms _root_.map_finset_sup
#print axioms sup_le_iff
#print axioms sup_const_le
#print axioms le_sup
#print axioms isLUB_sup
#print axioms isLUB_sup_id
#print axioms le_sup_of_le
#print axioms sup_union
#print axioms sup_const
#print axioms sup_bot
#print axioms sup_ite
#print axioms sup_mono_fun
#print axioms sup_mono
#print axioms sup_comm
#print axioms sup_attach
#print axioms sup_erase_bot
#print axioms sup_sdiff_right
#print axioms comp_sup_eq_sup_comp
#print axioms sup_coe
#print axioms sup_toFinset
#print axioms _root_.List.foldr_sup_eq_sup_toFinset
#print axioms subset_range_sup_succ
#print axioms sup_induction
#print axioms sup_le_of_le_directed
#print axioms sup_mem
#print axioms sup_eq_bot_iff
#print axioms sup_disjSum
#print axioms sup_eq_bot_of_isEmpty
#print axioms le_sup_dite_pos
#print axioms le_sup_dite_neg
#print axioms sup_eq_iSup
#print axioms sup_id_eq_sSup
#print axioms sup_id_set_eq_sUnion
#print axioms sup_set_eq_biUnion
#print axioms sup_eq_sSup_image
#print axioms exists_sup_ge
#print axioms exists_sup_eq_iSup
#print axioms inf
#print axioms inf_def
#print axioms inf_empty
#print axioms inf_cons
#print axioms inf_insert
#print axioms inf_image
#print axioms inf_map
#print axioms inf_singleton
#print axioms inf_inf
#print axioms inf_congr
#print axioms _root_.map_finset_inf
#print axioms le_inf_const_le
#print axioms inf_le
#print axioms isGLB_inf
#print axioms isGLB_inf_id
#print axioms inf_le_of_le
#print axioms inf_union
#print axioms inf_const
#print axioms inf_ite
#print axioms inf_mono_fun
#print axioms inf_mono
#print axioms inf_comm
#print axioms inf_attach
#print axioms inf_erase_top
#print axioms comp_inf_eq_inf_comp
#print axioms inf_coe
#print axioms _root_.List.foldr_inf_eq_inf_toFinset
#print axioms inf_induction
#print axioms inf_mem
#print axioms inf_eq_top_iff
#print axioms inf_disjSum
#print axioms inf_dite_pos_le
#print axioms inf_dite_neg_le
#print axioms toDual_sup
#print axioms toDual_inf
#print axioms ofDual_sup
#print axioms ofDual_inf
#print axioms sup_inf_distrib_left
#print axioms sup_inf_distrib_right
#print axioms disjoint_sup_right
#print axioms disjoint_sup_left
#print axioms inf_sup_distrib_left
#print axioms inf_sup_distrib_right
#print axioms codisjoint_inf_right
#print axioms codisjoint_inf_left
#print axioms sup_sdiff_left
#print axioms inf_sdiff_left
#print axioms inf_sdiff_right
#print axioms inf_himp_right
#print axioms sup_himp_right
#print axioms sup_himp_left
#print axioms compl_sup
#print axioms compl_inf
#print axioms comp_sup_eq_sup_comp_of_is_total
#print axioms le_sup_iff
#print axioms sup_eq_top_iff
#print axioms Nonempty.sup_eq_top_iff
#print axioms lt_sup_iff
#print axioms sup_lt_iff
#print axioms sup_mem_of_nonempty
#print axioms comp_inf_eq_inf_comp_of_is_total
#print axioms inf_le_iff
#print axioms inf_eq_bot_iff
#print axioms Nonempty.inf_eq_bot_iff
#print axioms inf_lt_iff
#print axioms lt_inf_iff
#print axioms inf_eq_iInf
#print axioms inf_id_eq_sInf
#print axioms inf_id_set_eq_sInter
#print axioms inf_set_eq_iInter
#print axioms inf_eq_sInf_image
#print axioms exists_inf_le
#print axioms exists_inf_eq_iInf
#print axioms sup_of_mem
#print axioms sup'
#print axioms coe_sup'
#print axioms sup'_cons
#print axioms sup'_insert
#print axioms sup'_singleton
#print axioms sup'_le_iff
#print axioms le_sup'
#print axioms isLUB_sup'
#print axioms le_sup'_of_le
#print axioms sup'_eq_of_forall
#print axioms sup'_const
#print axioms sup'_union
#print axioms sup'_comm
#print axioms sup'_induction
#print axioms sup'_mem
#print axioms sup'_congr
#print axioms comp_sup'_eq_sup'_comp
#print axioms _root_.map_finset_sup'
#print axioms sup'_image
#print axioms sup'_comp_eq_image
#print axioms sup'_map
#print axioms sup'_comp_eq_map
#print axioms sup'_mono
#print axioms sup'_mono_fun
#print axioms inf_of_mem
#print axioms inf'
#print axioms coe_inf'
#print axioms inf'_cons
#print axioms inf'_insert
#print axioms inf'_singleton
#print axioms le_inf'_iff
#print axioms le_inf'
#print axioms inf'_le
#print axioms isGLB_inf'
#print axioms inf'_le_of_le
#print axioms inf'_eq_of_forall
#print axioms inf'_const
#print axioms inf'_union
#print axioms inf'_comm
#print axioms comp_inf'_eq_inf'_comp
#print axioms inf'_induction
#print axioms inf'_mem
#print axioms inf'_congr
#print axioms _root_.map_finset_inf'
#print axioms inf'_image
#print axioms inf'_comp_eq_image
#print axioms inf'_map
#print axioms inf'_comp_eq_map
#print axioms inf'_mono
#print axioms sup'_eq_sup
#print axioms coe_sup_of_nonempty
#print axioms inf'_eq_inf
#print axioms coe_inf_of_nonempty
#print axioms sup_apply
#print axioms inf_apply
#print axioms sup'_apply
#print axioms inf'_apply
#print axioms toDual_sup'
#print axioms toDual_inf'
#print axioms ofDual_sup'
#print axioms ofDual_inf'
#print axioms sup'_inf_distrib_left
#print axioms sup'_inf_distrib_right
#print axioms inf'_sup_distrib_left
#print axioms inf'_sup_distrib_right
#print axioms comp_sup_eq_sup_comp_of_nonempty
#print axioms le_sup'_iff
#print axioms lt_sup'_iff
#print axioms sup'_lt_iff
#print axioms inf'_le_iff
#print axioms inf'_lt_iff
#print axioms lt_inf'_iff
#print axioms exists_mem_eq_sup'
#print axioms exists_mem_eq_inf'
#print axioms exists_mem_eq_sup
#print axioms exists_mem_eq_inf
#print axioms map_finset_sup
#print axioms count_finset_sup
#print axioms mem_sup
#print axioms sup_singleton_apply
#print axioms sup_singleton_eq_self

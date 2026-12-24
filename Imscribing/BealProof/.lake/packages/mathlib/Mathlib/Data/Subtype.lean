/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Simps.Basic

/-!
# Subtypes

This file provides basic API for subtypes, which are defined in core.

A subtype is a type made from restricting another type, say `α`, to its elements that satisfy some
predicate, say `p : α → Prop`. Specifically, it is the type of pairs `⟨val, property⟩` where
`val : α` and `property : p val`. It is denoted `Subtype p` and notation `{val : α // p val}` is
available.

A subtype has a natural coercion to the parent type, by coercing `⟨val, property⟩` to `val`. As
such, subtypes can be thought of as bundled sets, the difference being that elements of a set are
still of type `α` while elements of a subtype aren't.
-/

@[expose] public section


open Function

namespace Subtype

variable {α β γ : Sort*} {p q : α → Prop}

attribute [coe] Subtype.val

initialize_simps_projections Subtype (val → coe)

/-- A version of `x.property` or `x.2` where `p` is syntactically applied to the coercion of `x`
  instead of `x.1`. A similar result is `Subtype.mem` in `Mathlib/Data/Set/Basic.lean`. -/
-- This is a leftover from Lean 3: it is identical to `Subtype.property`, and should be deprecated.
theorem prop (x : Subtype p) : p x :=
#print axioms prop
  x.2

/-- An alternative version of `Subtype.forall`. This one is useful if Lean cannot figure out `q`
  when using `Subtype.forall` from right to left. -/
protected theorem forall' {q : ∀ x, p x → Prop} : (∀ x h, q x h) ↔ ∀ x : { a // p a }, q x x.2 :=
#print axioms forall
  (@Subtype.forall _ _ fun x ↦ q x.1 x.2).symm

/-- An alternative version of `Subtype.exists`. This one is useful if Lean cannot figure out `q`
  when using `Subtype.exists` from right to left. -/
protected theorem exists' {q : ∀ x, p x → Prop} : (∃ x h, q x h) ↔ ∃ x : { a // p a }, q x x.2 :=
#print axioms exists
  (@Subtype.exists _ _ fun x ↦ q x.1 x.2).symm

theorem heq_iff_coe_eq (h : ∀ x, p x ↔ q x) {a1 : { x // p x }} {a2 : { x // q x }} :
#print axioms heq_iff_coe_eq
    a1 ≍ a2 ↔ (a1 : α) = (a2 : α) :=
  Eq.rec
    (motive := fun (pp : (α → Prop)) _ ↦ ∀ a2' : {x // pp x}, a1 ≍ a2' ↔ (a1 : α) = (a2' : α))
    (by grind) (funext <| fun x ↦ propext (h x)) a2

lemma heq_iff_coe_heq {α β : Sort _} {p : α → Prop} {q : β → Prop} {a : {x // p x}}
#print axioms heq_iff_coe_heq
    {b : {y // q y}} (h : α = β) (h' : p ≍ q) : a ≍ b ↔ (a : α) ≍ (b : β) := by grind

@[deprecated Subtype.ext (since := "2025-09-10")]
theorem ext_val {a1 a2 : { x // p x }} : a1.1 = a2.1 → a1 = a2 :=
#print axioms ext_val
  Subtype.ext

@[deprecated Subtype.ext_iff (since := "2025-09-10")]
theorem ext_iff_val {a1 a2 : { x // p x }} : a1 = a2 ↔ a1.1 = a2.1 :=
#print axioms ext_iff_val
  Subtype.ext_iff

@[simp]
theorem coe_eta (a : { a // p a }) (h : p a) : mk (↑a) h = a :=
#print axioms coe_eta
  Subtype.ext rfl

theorem coe_mk (a h) : (@mk α p a h : α) = a :=
#print axioms coe_mk
  rfl

/-- Restatement of `Subtype.mk.injEq` as an iff. -/
theorem mk_eq_mk {a h a' h'} : @mk α p a h = @mk α p a' h' ↔ a = a' := by simp
#print axioms mk_eq_mk

theorem coe_eq_of_eq_mk {a : { a // p a }} {b : α} (h : ↑a = b) : a = ⟨b, h ▸ a.2⟩ :=
#print axioms coe_eq_of_eq_mk
  Subtype.ext h

theorem coe_eq_iff {a : { a // p a }} {b : α} : ↑a = b ↔ ∃ h, a = ⟨b, h⟩ := by grind
#print axioms coe_eq_iff

theorem coe_injective : Injective (fun (a : Subtype p) ↦ (a : α)) := fun _ _ ↦ Subtype.ext
#print axioms coe_injective

@[simp] theorem val_injective : Injective (@val _ p) :=
  coe_injective

theorem coe_inj {a b : Subtype p} : (a : α) = b ↔ a = b :=
#print axioms coe_inj
  coe_injective.eq_iff

theorem val_inj {a b : Subtype p} : a.val = b.val ↔ a = b :=
#print axioms val_inj
  coe_inj

lemma coe_ne_coe {a b : Subtype p} : (a : α) ≠ b ↔ a ≠ b := coe_injective.ne_iff
#print axioms coe_ne_coe

@[simp]
theorem _root_.exists_eq_subtype_mk_iff {a : Subtype p} {b : α} :
#print axioms _root_.exists_eq_subtype_mk_iff
    (∃ h : p b, a = Subtype.mk b h) ↔ ↑a = b :=
  coe_eq_iff.symm

@[simp]
theorem _root_.exists_subtype_mk_eq_iff {a : Subtype p} {b : α} :
#print axioms _root_.exists_subtype_mk_eq_iff
    (∃ h : p b, Subtype.mk b h = a) ↔ b = a := by grind

theorem _root_.Function.extend_val_apply {p : β → Prop} {g : {x // p x} → γ} {j : β → γ}
#print axioms _root_.Function.extend_val_apply
    {b : β} (hb : p b) : val.extend g j b = g ⟨b, hb⟩ :=
  val_injective.extend_apply g j ⟨b, hb⟩

theorem _root_.Function.extend_val_apply' {p : β → Prop} {g : {x // p x} → γ} {j : β → γ}
#print axioms _root_.Function.extend_val_apply
    {b : β} (hb : ¬p b) : val.extend g j b = j b := by
  grind [Function.extend]

/-- Restrict a (dependent) function to a subtype -/
def restrict {α} {β : α → Type*} (p : α → Prop) (f : ∀ x, β x) (x : Subtype p) : β x.1 :=
  f x

@[simp, grind =]
theorem restrict_apply {α} {β : α → Type*} (f : ∀ x, β x) (p : α → Prop) (x : Subtype p) :
#print axioms restrict_apply
    restrict p f x = f x.1 := by
  rfl

theorem restrict_def {α β} (f : α → β) (p : α → Prop) :
#print axioms restrict_def
    restrict p f = f ∘ (fun (a : Subtype p) ↦ a) := rfl

theorem restrict_injective {α β} {f : α → β} (p : α → Prop) (h : Injective f) :
#print axioms restrict_injective
    Injective (restrict p f) :=
  h.comp coe_injective

theorem surjective_restrict {α} {β : α → Type*} [ne : ∀ a, Nonempty (β a)] (p : α → Prop) :
#print axioms surjective_restrict
    Surjective fun f : ∀ x, β x ↦ restrict p f := by
  classical
  exact fun f ↦ ⟨fun x ↦ if h : p x then f ⟨x, h⟩ else Nonempty.some (ne x), by grind⟩

/-- Defining a map into a subtype, this can be seen as a "coinduction principle" of `Subtype` -/
@[simps]
def coind {α β} (f : α → β) {p : β → Prop} (h : ∀ a, p (f a)) : α → Subtype p := fun a ↦ ⟨f a, h a⟩

theorem coind_injective {α β} {f : α → β} {p : β → Prop} (h : ∀ a, p (f a)) (hf : Injective f) :
#print axioms coind_injective
    Injective (coind f h) := fun x y hxy ↦ hf <| by apply congr_arg Subtype.val hxy

/-- Restriction of a function to a function on subtypes. -/
@[simps]
def map {p : α → Prop} {q : β → Prop} (f : α → β) (h : ∀ a, p a → q (f a)) :
    Subtype p → Subtype q :=
  fun x ↦ ⟨f x, h x x.prop⟩

theorem map_def {p : α → Prop} {q : β → Prop} (f : α → β) (h : ∀ a, p a → q (f a)) :
#print axioms map_def
    map f h = fun x ↦ ⟨f x, h x x.prop⟩ :=
  rfl

theorem map_comp {p : α → Prop} {q : β → Prop} {r : γ → Prop} {x : Subtype p}
#print axioms map_comp
    (f : α → β) (h : ∀ a, p a → q (f a)) (g : β → γ) (l : ∀ a, q a → r (g a)) :
    map g l (map f h x) = map (g ∘ f) (fun a ha ↦ l (f a) <| h a ha) x :=
  rfl

theorem map_id {p : α → Prop} {h : ∀ a, p a → p (id a)} : map (@id α) h = id :=
#print axioms map_id
  funext fun _ ↦ rfl

theorem map_injective {p : α → Prop} {q : β → Prop} {f : α → β} (h : ∀ a, p a → q (f a))
#print axioms map_injective
    (hf : Injective f) : Injective (map f h) :=
  coind_injective _ <| hf.comp coe_injective

theorem map_involutive {p : α → Prop} {f : α → α} (h : ∀ a, p a → p (f a))
#print axioms map_involutive
    (hf : Involutive f) : Involutive (map f h) :=
  fun x ↦ Subtype.ext (hf x)

theorem map_eq {p : α → Prop} {q : β → Prop} {f g : α → β}
#print axioms map_eq
    (h₁ : ∀ a : α, p a → q (f a)) (h₂ : ∀ a : α, p a → q (g a))
    {x y : Subtype p} :
    map f h₁ x = map g h₂ y ↔ f x = g y :=
  Subtype.ext_iff

theorem map_ne {p : α → Prop} {q : β → Prop} {f g : α → β}
#print axioms map_ne
    (h₁ : ∀ a : α, p a → q (f a)) (h₂ : ∀ a : α, p a → q (g a))
    {x y : Subtype p} :
    map f h₁ x ≠ map g h₂ y ↔ f x ≠ g y :=
  map_eq h₁ h₂ |>.not

instance [HasEquiv α] (p : α → Prop) : HasEquiv (Subtype p) :=
  ⟨fun s t ↦ (s : α) ≈ (t : α)⟩

theorem equiv_iff [HasEquiv α] {p : α → Prop} {s t : Subtype p} : s ≈ t ↔ (s : α) ≈ (t : α) :=
#print axioms equiv_iff
  Iff.rfl

variable [Setoid α]

protected theorem refl (s : Subtype p) : s ≈ s :=
#print axioms refl
  Setoid.refl _

protected theorem symm {s t : Subtype p} (h : s ≈ t) : t ≈ s :=
#print axioms symm
  Setoid.symm h

protected theorem trans {s t u : Subtype p} (h₁ : s ≈ t) (h₂ : t ≈ u) : s ≈ u :=
#print axioms trans
  Setoid.trans h₁ h₂

theorem equivalence (p : α → Prop) : Equivalence (@HasEquiv.Equiv (Subtype p) _) :=
#print axioms equivalence
  .mk (Subtype.refl) (@Subtype.symm _ p _) (@Subtype.trans _ p _)

instance (p : α → Prop) : Setoid (Subtype p) :=
  Setoid.mk (· ≈ ·) (equivalence p)

end Subtype

namespace Subtype

/-! Some facts about sets, which require that `α` is a type. -/
variable {α : Type*}

@[simp]
theorem coe_prop {S : Set α} (a : { a // a ∈ S }) : ↑a ∈ S :=
#print axioms coe_prop
  a.prop

theorem val_prop {S : Set α} (a : { a // a ∈ S }) : a.val ∈ S :=
#print axioms val_prop
  a.prop

end Subtype

#print axioms prop
#print axioms forall'
#print axioms exists'
#print axioms heq_iff_coe_eq
#print axioms heq_iff_coe_heq
#print axioms ext_val
#print axioms ext_iff_val
#print axioms coe_eta
#print axioms coe_mk
#print axioms mk_eq_mk
#print axioms coe_eq_of_eq_mk
#print axioms coe_eq_iff
#print axioms coe_injective
#print axioms coe_inj
#print axioms val_inj
#print axioms coe_ne_coe
#print axioms _root_.exists_eq_subtype_mk_iff
#print axioms _root_.exists_subtype_mk_eq_iff
#print axioms _root_.Function.extend_val_apply
#print axioms _root_.Function.extend_val_apply'
#print axioms restrict
#print axioms restrict_apply
#print axioms restrict_def
#print axioms restrict_injective
#print axioms surjective_restrict
#print axioms coind
#print axioms coind_injective
#print axioms map
#print axioms map_def
#print axioms map_comp
#print axioms map_id
#print axioms map_injective
#print axioms map_involutive
#print axioms map_eq
#print axioms map_ne
#print axioms equiv_iff
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms equivalence
#print axioms coe_prop
#print axioms val_prop

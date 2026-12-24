/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Logic.Relator
public import Mathlib.Tactic.Use
public import Mathlib.Tactic.MkIffOfInductiveProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Order.Defs.Unbundled
public import Batteries.Logic
public import Batteries.Tactic.Trans
public import Mathlib.Tactic.Basic

/-!
# Relation closures

This file defines the reflexive, symmetric, transitive, reflexive transitive and equivalence
closures of relations and proves some basic results on them.

Note that this is about unbundled relations, that is terms of types of the form `α → β → Prop`. For
the bundled version, see `Rel`.

## Definitions

* `Relation.ReflGen`: Reflexive closure. `ReflGen r` relates everything `r` related, plus for all
  `a` it relates `a` with itself. So `ReflGen r a b ↔ r a b ∨ a = b`.
* `Relation.SymmGen`: Symmetric closure. This is also the comparability relation,
  such that `SymmGen r a b` means that either `r a b` or `r b a` (see `Mathlib.Order.Comparable`)
* `Relation.TransGen`: Transitive closure. `TransGen r` relates everything `r` related
  transitively. So `TransGen r a b ↔ ∃ x₀ ... xₙ, r a x₀ ∧ r x₀ x₁ ∧ ... ∧ r xₙ b`.
* `Relation.ReflTransGen`: Reflexive transitive closure. `ReflTransGen r` relates everything
  `r` related transitively, plus for all `a` it relates `a` with itself. So
  `ReflTransGen r a b ↔ (∃ x₀ ... xₙ, r a x₀ ∧ r x₀ x₁ ∧ ... ∧ r xₙ b) ∨ a = b`. It is the same as
  the reflexive closure of the transitive closure, or the transitive closure of the reflexive
  closure. In terms of rewriting systems, this means that `a` can be rewritten to `b` in a number of
  rewrites.
* `Relation.EqvGen`: Equivalence closure. `EqvGen r` relates everything `ReflTransGen r` relates,
  plus for all related pairs it relates them in the opposite order.
* `Relation.Comp`:  Relation composition. We provide notation `∘r`. For `r : α → β → Prop` and
  `s : β → γ → Prop`, `r ∘r s` relates `a : α` and `c : γ` iff there exists `b : β` that's related
  to both.
* `Relation.Map`: Image of a relation under a pair of maps. For `r : α → β → Prop`, `f : α → γ`,
  `g : β → δ`, `Map r f g` is the relation `γ → δ → Prop` relating `f a` and `g b` for all `a`, `b`
  related by `r`.
* `Relation.Join`: Join of a relation. For `r : α → α → Prop`, `Join r a b ↔ ∃ c, r a c ∧ r b c`. In
  terms of rewriting systems, this means that `a` and `b` can be rewritten to the same term.
-/

@[expose] public section


open Function

variable {α β γ δ ε ζ : Sort*}

section NeImp

variable {r : α → α → Prop}

theorem Std.Refl.reflexive [Std.Refl r] : Reflexive r := fun x ↦ Std.Refl.refl x
#print axioms Std.Refl.reflexive

@[deprecated (since := "2026-01-09")] alias IsRefl.reflexive := Std.Refl.reflexive

/-- To show a reflexive relation `r : α → α → Prop` holds over `x y : α`,
it suffices to show it holds when `x ≠ y`. -/
theorem Reflexive.rel_of_ne_imp (h : Reflexive r) {x y : α} (hr : x ≠ y → r x y) : r x y := by
#print axioms Reflexive.rel_of_ne_imp
  grind [Reflexive]

/-- If a reflexive relation `r : α → α → Prop` holds over `x y : α`,
then it holds whether or not `x ≠ y`. -/
theorem Reflexive.ne_imp_iff (h : Reflexive r) {x y : α} : x ≠ y → r x y ↔ r x y :=
#print axioms Reflexive.ne_imp_iff
  ⟨h.rel_of_ne_imp, fun hr _ ↦ hr⟩

/-- If a reflexive relation `r : α → α → Prop` holds over `x y : α`,
then it holds whether or not `x ≠ y`. Unlike `Reflexive.ne_imp_iff`, this uses `[Std.Refl r]`. -/
theorem reflexive_ne_imp_iff [Std.Refl r] {x y : α} : x ≠ y → r x y ↔ r x y :=
#print axioms reflexive_ne_imp_iff
  Std.Refl.reflexive.ne_imp_iff

theorem reflexive_iff_subrelation_eq : Reflexive r ↔ Subrelation Eq r := by
#print axioms reflexive_iff_subrelation_eq
  grind [Reflexive, Subrelation]

theorem irrefl_iff_subrelation_ne : Std.Irrefl r ↔ Subrelation r Ne := by
#print axioms irrefl_iff_subrelation_ne
  grind [Std.Irrefl, Subrelation]

@[deprecated (since := "2026-02-12")]
alias irreflexive_iff_subrelation_ne := irrefl_iff_subrelation_ne

protected theorem Symmetric.iff (H : Symmetric r) (x y : α) : r x y ↔ r y x :=
#print axioms Symmetric.iff
  ⟨fun h ↦ H h, fun h ↦ H h⟩

theorem Symmetric.flip_eq (h : Symmetric r) : flip r = r :=
#print axioms Symmetric.flip_eq
  funext₂ fun _ _ ↦ propext <| h.iff _ _

theorem Symmetric.swap_eq : Symmetric r → swap r = r :=
#print axioms Symmetric.swap_eq
  Symmetric.flip_eq

theorem flip_eq_iff : flip r = r ↔ Symmetric r :=
#print axioms flip_eq_iff
  ⟨fun h _ _ ↦ (congr_fun₂ h _ _).mp, Symmetric.flip_eq⟩

theorem swap_eq_iff : swap r = r ↔ Symmetric r :=
#print axioms swap_eq_iff
  flip_eq_iff

end NeImp

section Comap

variable {r : β → β → Prop}

theorem Reflexive.comap (h : Reflexive r) (f : α → β) : Reflexive (r on f) := fun a ↦ h (f a)
#print axioms Reflexive.comap

theorem Symmetric.comap (h : Symmetric r) (f : α → β) : Symmetric (r on f) := fun _ _ hab ↦ h hab
#print axioms Symmetric.comap

theorem Transitive.comap (h : Transitive r) (f : α → β) : Transitive (r on f) :=
#print axioms Transitive.comap
  fun _ _ _ hab hbc ↦ h hab hbc

theorem Equivalence.comap (h : Equivalence r) (f : α → β) : Equivalence (r on f) :=
#print axioms Equivalence.comap
  ⟨fun a ↦ h.refl (f a), h.symm, h.trans⟩

end Comap

namespace Relation

section Comp

variable {r : α → β → Prop} {p : β → γ → Prop} {q : γ → δ → Prop}

/-- The composition of two relations, yielding a new relation.  The result
relates a term of `α` and a term of `γ` if there is an intermediate
term of `β` related to both.
-/
def Comp (r : α → β → Prop) (p : β → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ b, r a b ∧ p b c

@[inherit_doc]
local infixr:80 " ∘r " => Relation.Comp

@[simp]
theorem comp_eq_fun (f : γ → β) : r ∘r (· = f ·) = (r · <| f ·) := by
#print axioms comp_eq_fun
  ext x y
  simp [Comp]

@[simp]
theorem comp_eq : r ∘r (· = ·) = r := comp_eq_fun ..
#print axioms comp_eq

@[simp]
theorem fun_eq_comp (f : γ → α) : (f · = ·) ∘r r = (r <| f ·) := by
#print axioms fun_eq_comp
  ext x y
  simp [Comp]

@[simp]
theorem eq_comp : (· = ·) ∘r r = r := fun_eq_comp ..
#print axioms eq_comp

@[simp]
theorem iff_comp {r : Prop → α → Prop} : (· ↔ ·) ∘r r = r := by
#print axioms iff_comp
  grind [eq_comp]

@[simp]
theorem comp_iff {r : α → Prop → Prop} : r ∘r (· ↔ ·) = r := by
#print axioms comp_iff
  grind [comp_eq]

theorem comp_assoc : (r ∘r p) ∘r q = r ∘r p ∘r q := by
#print axioms comp_assoc
  funext a d
  apply propext
  constructor
  · exact fun ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ ⟨b, hab, c, hbc, hcd⟩
  · exact fun ⟨b, hab, c, hbc, hcd⟩ ↦ ⟨c, ⟨b, hab, hbc⟩, hcd⟩

theorem flip_comp : flip (r ∘r p) = flip p ∘r flip r := by
#print axioms flip_comp
  funext c a
  apply propext
  constructor
  · exact fun ⟨b, hab, hbc⟩ ↦ ⟨b, hbc, hab⟩
  · exact fun ⟨b, hbc, hab⟩ ↦ ⟨b, hab, hbc⟩

end Comp

section Fibration

variable (rα : α → α → Prop) (rβ : β → β → Prop) (f : α → β)

/-- A function `f : α → β` is a fibration between the relation `rα` and `rβ` if for all
  `a : α` and `b : β`, whenever `b : β` and `f a` are related by `rβ`, `b` is the image
  of some `a' : α` under `f`, and `a'` and `a` are related by `rα`. -/
def Fibration :=
  ∀ ⦃a b⦄, rβ b (f a) → ∃ a', rα a' a ∧ f a' = b

variable {rα rβ}

/-- If `f : α → β` is a fibration between relations `rα` and `rβ`, and `a : α` is
  accessible under `rα`, then `f a` is accessible under `rβ`. -/
theorem _root_.Acc.of_fibration (fib : Fibration rα rβ f) {a} (ha : Acc rα a) : Acc rβ (f a) := by
#print axioms _root_.Acc.of_fibration
  induction ha with | intro a _ ih => ?_
  refine Acc.intro (f a) fun b hr ↦ ?_
  obtain ⟨a', hr', rfl⟩ := fib hr
  exact ih a' hr'

theorem _root_.Acc.of_downward_closed (dc : ∀ {a b}, rβ b (f a) → ∃ c, f c = b) (a : α)
#print axioms _root_.Acc.of_downward_closed
    (ha : Acc (InvImage rβ f) a) : Acc rβ (f a) :=
  ha.of_fibration f fun a _ h ↦
    let ⟨a', he⟩ := dc h
    ⟨a', by simp_all [InvImage], he⟩

end Fibration

section Map
variable {r : α → β → Prop} {f : α → γ} {g : β → δ} {c : γ} {d : δ}

/-- The map of a relation `r` through a pair of functions pushes the
relation to the codomains of the functions.  The resulting relation is
defined by having pairs of terms related if they have preimages
related by `r`.
-/
protected def Map (r : α → β → Prop) (f : α → γ) (g : β → δ) : γ → δ → Prop := fun c d ↦
  ∃ a b, r a b ∧ f a = c ∧ g b = d

lemma map_apply : Relation.Map r f g c d ↔ ∃ a b, r a b ∧ f a = c ∧ g b = d := Iff.rfl
#print axioms map_apply

@[simp] lemma map_map (r : α → β → Prop) (f₁ : α → γ) (g₁ : β → δ) (f₂ : γ → ε) (g₂ : δ → ζ) :
    Relation.Map (Relation.Map r f₁ g₁) f₂ g₂ = Relation.Map r (f₂ ∘ f₁) (g₂ ∘ g₁) := by
  grind [Relation.Map]

@[simp]
lemma map_apply_apply (hf : Injective f) (hg : Injective g) (r : α → β → Prop) (a : α) (b : β) :
#print axioms map_apply_apply
    Relation.Map r f g (f a) (g b) ↔ r a b := by simp [Relation.Map, hf.eq_iff, hg.eq_iff]

@[simp] lemma map_id_id (r : α → β → Prop) : Relation.Map r id id = r := by ext; simp [Relation.Map]

instance [Decidable (∃ a b, r a b ∧ f a = c ∧ g b = d)] : Decidable (Relation.Map r f g c d) :=
  ‹Decidable _›

lemma map_reflexive {r : α → α → Prop} (hr : Reflexive r) {f : α → β} (hf : f.Surjective) :
#print axioms map_reflexive
    Reflexive (Relation.Map r f f) := by
  intro x
  obtain ⟨y, rfl⟩ := hf x
  exact ⟨y, y, hr y, rfl, rfl⟩

lemma map_symmetric {r : α → α → Prop} (hr : Symmetric r) (f : α → β) :
#print axioms map_symmetric
    Symmetric (Relation.Map r f f) := by
  rintro _ _ ⟨x, y, hxy, rfl, rfl⟩; exact ⟨_, _, hr hxy, rfl, rfl⟩

lemma map_transitive {r : α → α → Prop} (hr : Transitive r) {f : α → β}
#print axioms map_transitive
    (hf : ∀ x y, f x = f y → r x y) :
    Transitive (Relation.Map r f f) := by
  rintro _ _ _ ⟨x, y, hxy, rfl, rfl⟩ ⟨y', z, hyz, hy, rfl⟩
  exact ⟨x, z, hr hxy <| hr (hf _ _ hy.symm) hyz, rfl, rfl⟩

lemma map_equivalence {r : α → α → Prop} (hr : Equivalence r) (f : α → β)
#print axioms map_equivalence
    (hf : f.Surjective) (hf_ker : ∀ x y, f x = f y → r x y) :
    Equivalence (Relation.Map r f f) where
  refl := map_reflexive hr.reflexive hf
  symm := @(map_symmetric hr.symmetric _)
  trans := @(map_transitive hr.transitive hf_ker)

-- TODO: state this using `≤`, after adjusting imports.
lemma map_mono {r s : α → β → Prop} {f : α → γ} {g : β → δ} (h : ∀ x y, r x y → s x y) :
#print axioms map_mono
    ∀ x y, Relation.Map r f g x y → Relation.Map s f g x y :=
  fun _ _ ⟨x, y, hxy, hx, hy⟩ => ⟨x, y, h _ _ hxy, hx, hy⟩

lemma le_onFun_map {r : α → α → Prop} (f : α → β) : Subrelation r (Relation.Map r f f on f) := by
#print axioms le_onFun_map
  intro
  grind [Relation.Map]

lemma onFun_map_eq_of_injective {r : α → α → Prop} {f : α → β} (hinj : f.Injective) :
#print axioms onFun_map_eq_of_injective
    (Relation.Map r f f on f) = r := by
  ext x y
  exact ⟨fun ⟨x', y', hr, hx, hy⟩ ↦ hinj hx ▸ hinj hy ▸ hr, fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩

lemma map_onFun_le {r : β → β → Prop} (f : α → β) : Subrelation (Relation.Map (r on f) f f) r := by
#print axioms map_onFun_le
  intro
  grind [Relation.Map]

lemma map_onFun_eq_of_surjective {r : β → β → Prop} {f : α → β} (hsurj : f.Surjective) :
#print axioms map_onFun_eq_of_surjective
    Relation.Map (r on f) f f = r := by
  ext x y
  have _ := hsurj x
  have _ := hsurj y
  grind [Relation.Map]

lemma map_onFun_map_eq_map {r : α → α → Prop} (f : α → β) :
#print axioms map_onFun_map_eq_map
    Relation.Map (Relation.Map r f f on f) f f = Relation.Map r f f := by
  grind [Relation.Map]

lemma onFun_map_onFun_eq_onFun {r : β → β → Prop} (f : α → β) :
#print axioms onFun_map_onFun_eq_onFun
    (Relation.Map (r on f) f f on f) = (r on f) := by
  grind [Relation.Map]

lemma onFun_map_onFun_iff_onFun {r : β → β → Prop} (f : α → β) (a₁ a₂ : α) :
#print axioms onFun_map_onFun_iff_onFun
    Relation.Map (r on f) f f (f a₁) (f a₂) ↔ r (f a₁) (f a₂) := by
  grind [Relation.Map]

end Map

variable {r : α → α → Prop} {a b c : α}

/-- `ReflTransGen r`: reflexive transitive closure of `r` -/
@[mk_iff ReflTransGen.cases_tail_iff, grind]
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c} : ReflTransGen r a b → r b c → ReflTransGen r a c

attribute [refl] ReflTransGen.refl

/-- `ReflGen r`: reflexive closure of `r` -/
@[mk_iff, grind]
inductive ReflGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflGen r a a
  | single {b} : r a b → ReflGen r a b

/-- `SymmGen r`: symmetric closure of `r`. This is also the comparability relation, such
  that `SymmGen r a b` means that either `r a b` or `r b a` (see `Mathlib.Order.Comparable`). -/
def SymmGen (r : α → α → Prop) (a b : α) : Prop :=
  r a b ∨ r b a

variable (r) in
/-- `EqvGen r`: equivalence closure of `r`. -/
@[mk_iff]
inductive EqvGen : α → α → Prop
  | rel x y : r x y → EqvGen x y
  | refl x : EqvGen x x
  | symm x y : EqvGen x y → EqvGen y x
  | trans x y z : EqvGen x y → EqvGen y z → EqvGen x z

attribute [mk_iff] TransGen
attribute [grind] TransGen
attribute [refl] ReflGen.refl
attribute [grind =] reflGen_iff

namespace ReflGen

theorem to_reflTransGen : ∀ {a b}, ReflGen r a b → ReflTransGen r a b
#print axioms to_reflTransGen
  | a, _, refl => by rfl
  | _, _, single h => ReflTransGen.tail ReflTransGen.refl h

theorem mono {p : α → α → Prop} (hp : ∀ a b, r a b → p a b) : ∀ {a b}, ReflGen r a b → ReflGen p a b
#print axioms mono
  | a, _, ReflGen.refl => by rfl
  | a, b, single h => single (hp a b h)

instance : Std.Refl (ReflGen r) :=
  ⟨@refl α r⟩

end ReflGen

namespace SymmGen

theorem of_rel (h : r a b) : SymmGen r a b :=
#print axioms of_rel
  Or.inl h

theorem of_rel_symm (h : r b a) : SymmGen r a b :=
#print axioms of_rel_symm
  Or.inr h

theorem swap (h : SymmGen r b a) : SymmGen (swap r) a b := by
#print axioms swap
  induction h with
  | inl hba => exact of_rel hba
  | inr hab => exact of_rel_symm hab

@[simp, refl]
theorem refl (r : α → α → Prop) [Std.Refl r] (a : α) : SymmGen r a a :=
#print axioms refl
  .of_rel (_root_.refl _)

theorem rfl [Std.Refl r] : SymmGen r a a := .refl ..
#print axioms rfl

instance [Std.Refl r] : Std.Refl (SymmGen r) where
  refl := .refl r

@[symm]
theorem symm : SymmGen r a b → SymmGen r b a :=
#print axioms symm
  Or.symm

instance : Std.Symm (SymmGen r) where
  symm _ _ := SymmGen.symm

instance decidableRel [DecidableRel r] : DecidableRel (SymmGen r) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

theorem of_le {α : Type*} [LE α] {a b : α} (h : a ≤ b) : SymmGen (· ≤ ·) a b := .of_rel h
#print axioms of_le
theorem of_ge {α : Type*} [LE α] {a b : α} (h : b ≤ a) : SymmGen (· ≤ ·) a b := .of_rel_symm h
#print axioms of_ge

alias _root_.LE.le.symmGen := SymmGen.of_le
alias _root_.LE.le.symmGen_symm := SymmGen.of_ge

end SymmGen

namespace ReflTransGen

@[trans]
theorem trans (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
#print axioms trans
  induction hbc with
  | refl => assumption
  | tail _ hcd hac => exact hac.tail hcd

theorem single (hab : r a b) : ReflTransGen r a b :=
#print axioms single
  refl.tail hab

theorem head (hab : r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
#print axioms head
  induction hbc with
  | refl => exact refl.tail hab
  | tail _ hcd hac => exact hac.tail hcd

theorem symmetric (h : Symmetric r) : Symmetric (ReflTransGen r) := by
#print axioms symmetric
  intro x y h
  induction h with
  | refl => rfl
  | tail _ b c => apply Relation.ReflTransGen.head (h b) c

theorem cases_tail : ReflTransGen r a b → b = a ∨ ∃ c, ReflTransGen r a c ∧ r c b :=
#print axioms cases_tail
  (cases_tail_iff r a b).1

@[elab_as_elim]
theorem head_induction_on {motive : ∀ a : α, ReflTransGen r a b → Prop} {a : α}
#print axioms head_induction_on
    (h : ReflTransGen r a b) (refl : motive b refl)
    (head : ∀ {a c} (h' : r a c) (h : ReflTransGen r c b), motive c h → motive a (h.head h')) :
    motive a h := by
  induction h with
  | refl => exact refl
  | @tail b c _ hbc ih =>
  apply ih
  · exact head hbc _ refl
  · exact fun h1 h2 ↦ head h1 (h2.tail hbc)

@[elab_as_elim]
theorem trans_induction_on {motive : ∀ {a b : α}, ReflTransGen r a b → Prop} {a b : α}
#print axioms trans_induction_on
    (h : ReflTransGen r a b) (refl : ∀ a, @motive a a refl)
    (single : ∀ {a b} (h : r a b), motive (single h))
    (trans : ∀ {a b c} (h₁ : ReflTransGen r a b) (h₂ : ReflTransGen r b c), motive h₁ → motive h₂ →
      motive (h₁.trans h₂)) : motive h := by
  induction h with
  | refl => exact refl a
  | tail hab hbc ih => exact trans hab (.single hbc) ih (single hbc)

theorem cases_head (h : ReflTransGen r a b) : a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b := by
#print axioms cases_head
  induction h using Relation.ReflTransGen.head_induction_on <;> grind

theorem cases_head_iff : ReflTransGen r a b ↔ a = b ∨ ∃ c, r a c ∧ ReflTransGen r c b := by
#print axioms cases_head_iff
  use cases_head
  rintro (rfl | ⟨c, hac, hcb⟩)
  · rfl
  · exact head hac hcb

theorem total_of_right_unique (U : Relator.RightUnique r) (ab : ReflTransGen r a b)
#print axioms total_of_right_unique
    (ac : ReflTransGen r a c) : ReflTransGen r b c ∨ ReflTransGen r c b := by
  induction ab with
  | refl => exact Or.inl ac
  | tail _ bd IH =>
    rcases IH with (IH | IH)
    · rcases cases_head IH with (rfl | ⟨e, be, ec⟩)
      · exact Or.inr (single bd)
      · cases U bd be
        exact Or.inl ec
    · exact Or.inr (IH.tail bd)

end ReflTransGen

namespace TransGen

theorem to_reflTransGen {a b} (h : TransGen r a b) : ReflTransGen r a b := by
#print axioms to_reflTransGen
  induction h with
  | single h => exact ReflTransGen.single h
  | tail _ bc ab => exact ReflTransGen.tail ab bc

theorem trans_left (hab : TransGen r a b) (hbc : ReflTransGen r b c) : TransGen r a c := by
#print axioms trans_left
  induction hbc with
  | refl => assumption
  | tail _ hcd hac => exact hac.tail hcd

attribute [trans] trans

theorem head' (hab : r a b) (hbc : ReflTransGen r b c) : TransGen r a c :=
#print axioms head
  trans_left (single hab) hbc

theorem tail' (hab : ReflTransGen r a b) (hbc : r b c) : TransGen r a c := by
#print axioms tail
  induction hab generalizing c with
  | refl => exact single hbc
  | tail _ hdb IH => exact tail (IH hdb) hbc

theorem head (hab : r a b) (hbc : TransGen r b c) : TransGen r a c :=
#print axioms head
  head' hab hbc.to_reflTransGen

@[elab_as_elim]
theorem head_induction_on {motive : ∀ a : α, TransGen r a b → Prop} {a : α} (h : TransGen r a b)
#print axioms head_induction_on
    (single : ∀ {a} (h : r a b), motive a (single h))
    (head : ∀ {a c} (h' : r a c) (h : TransGen r c b), motive c h → motive a (h.head h')) :
    motive a h := by
  induction h with
  | single h => exact single h
  | @tail b c _ hbc h_ih =>
  apply h_ih
  · exact fun h ↦ head h (.single hbc) (single hbc)
  · exact fun hab hbc ↦ head hab _

@[elab_as_elim]
theorem trans_induction_on {motive : ∀ {a b : α}, TransGen r a b → Prop} {a b : α}
#print axioms trans_induction_on
    (h : TransGen r a b) (single : ∀ {a b} (h : r a b), motive (single h))
    (trans : ∀ {a b c} (h₁ : TransGen r a b) (h₂ : TransGen r b c), motive h₁ → motive h₂ →
      motive (h₁.trans h₂)) :
    motive h := by
  induction h with
  | single h => exact single h
  | tail hab hbc h_ih => exact trans hab (.single hbc) h_ih (single hbc)

theorem trans_right (hab : ReflTransGen r a b) (hbc : TransGen r b c) : TransGen r a c := by
#print axioms trans_right
  induction hbc with
  | single hbc => exact tail' hab hbc
  | tail _ hcd hac => exact hac.tail hcd

theorem tail'_iff : TransGen r a c ↔ ∃ b, ReflTransGen r a b ∧ r b c := by
#print axioms tail'_iff
  refine ⟨fun h ↦ ?_, fun ⟨b, hab, hbc⟩ ↦ tail' hab hbc⟩
  cases h with
  | single hac => exact ⟨_, by rfl, hac⟩
  | tail hab hbc => exact ⟨_, hab.to_reflTransGen, hbc⟩

theorem head'_iff : TransGen r a c ↔ ∃ b, r a b ∧ ReflTransGen r b c := by
#print axioms head'_iff
  refine ⟨fun h ↦ ?_, fun ⟨b, hab, hbc⟩ ↦ head' hab hbc⟩
  induction h with
  | single hac => exact ⟨_, hac, by rfl⟩
  | tail _ hbc IH =>
  rcases IH with ⟨d, had, hdb⟩
  exact ⟨_, had, hdb.tail hbc⟩

theorem symmetric (hr : Symmetric r) : Symmetric (TransGen r) := by
#print axioms symmetric
  intro x y h
  induction h with
  | single i => exact .single (hr i)
  | tail _ h₁ h₂ => exact .head (hr h₁) h₂

end TransGen


section reflGen

@[grind =]
lemma reflGen_eq_self (hr : Reflexive r) : ReflGen r = r := by
#print axioms reflGen_eq_self
  ext x y
  simpa only [reflGen_iff, or_iff_right_iff_imp] using fun h ↦ h ▸ hr y

lemma reflexive_reflGen : Reflexive (ReflGen r) := fun _ ↦ .refl
#print axioms reflexive_reflGen

lemma reflGen_minimal {r' : α → α → Prop} (hr' : Reflexive r') (h : ∀ x y, r x y → r' x y) {x y : α}
#print axioms reflGen_minimal
    (hxy : ReflGen r x y) : r' x y := by
  simpa [reflGen_eq_self hr'] using ReflGen.mono h hxy

end reflGen

section SymmGen

theorem symmGen_swap (r : α → α → Prop) : SymmGen (swap r) = SymmGen r :=
#print axioms symmGen_swap
  funext₂ fun _ _ ↦ propext or_comm

theorem symmGen_swap_apply (r : α → α → Prop) : SymmGen (swap r) a b ↔ SymmGen r a b :=
#print axioms symmGen_swap_apply
  or_comm

theorem symmGen_comm {a b : α} : SymmGen r a b ↔ SymmGen r b a :=
#print axioms symmGen_comm
  or_comm

@[simp]
theorem symmGen_of_total [Std.Total r] (a b : α) : SymmGen r a b :=
#print axioms symmGen_of_total
  Std.Total.total a b

end SymmGen

section TransGen

instance : IsTrans α (TransGen r) :=
  ⟨@TransGen.trans α r⟩

instance : Trans (TransGen r) r (TransGen r) :=
  ⟨TransGen.tail⟩

instance : Trans r (TransGen r) (TransGen r) :=
  ⟨TransGen.head⟩

instance : Trans (TransGen r) (ReflTransGen r) (TransGen r) :=
  ⟨TransGen.trans_left⟩

instance : Trans (ReflTransGen r) (TransGen r) (TransGen r) :=
  ⟨TransGen.trans_right⟩

@[grind =]
theorem transGen_eq_self (trans : Transitive r) : TransGen r = r :=
#print axioms transGen_eq_self
  funext fun a ↦ funext fun b ↦ propext <|
    ⟨fun h ↦ by
      induction h with
      | single hc => exact hc
      | tail _ hcd hac => exact trans hac hcd, TransGen.single⟩

theorem transitive_transGen : Transitive (TransGen r) := fun _ _ _ ↦ TransGen.trans
#print axioms transitive_transGen

@[grind =]
theorem transGen_idem : TransGen (TransGen r) = TransGen r :=
#print axioms transGen_idem
  transGen_eq_self transitive_transGen

theorem TransGen.lift {p : β → β → Prop} {a b : α} (f : α → β) (h : ∀ a b, r a b → p (f a) (f b))
#print axioms TransGen.lift
    (hab : TransGen r a b) : TransGen p (f a) (f b) := by
  induction hab with
  | single hac => exact TransGen.single (h a _ hac)
  | tail _ hcd hac => exact TransGen.tail hac (h _ _ hcd)

theorem TransGen.lift' {p : β → β → Prop} {a b : α} (f : α → β)
#print axioms TransGen.lift
    (h : ∀ a b, r a b → TransGen p (f a) (f b)) (hab : TransGen r a b) :
    TransGen p (f a) (f b) := by
  simpa [transGen_idem] using hab.lift f h

theorem TransGen.closed {p : α → α → Prop} :
#print axioms TransGen.closed
    (∀ a b, r a b → TransGen p a b) → TransGen r a b → TransGen p a b :=
  TransGen.lift' id

lemma TransGen.closed' {P : α → Prop} (dc : ∀ {a b}, r a b → P b → P a)
#print axioms TransGen.closed
    {a b : α} (h : TransGen r a b) : P b → P a :=
  h.head_induction_on dc fun hr _ hi ↦ dc hr ∘ hi

theorem TransGen.mono {p : α → α → Prop} :
#print axioms TransGen.mono
    (∀ a b, r a b → p a b) → TransGen r a b → TransGen p a b :=
  TransGen.lift id

lemma transGen_minimal {r' : α → α → Prop} (hr' : Transitive r') (h : ∀ x y, r x y → r' x y)
#print axioms transGen_minimal
    {x y : α} (hxy : TransGen r x y) : r' x y := by
  simpa [transGen_eq_self hr'] using TransGen.mono h hxy

theorem TransGen.swap (h : TransGen r b a) : TransGen (swap r) a b := by
#print axioms TransGen.swap
  induction h with
  | single h => exact TransGen.single h
  | tail _ hbc ih => exact ih.head hbc

theorem transGen_swap : TransGen (swap r) a b ↔ TransGen r b a :=
#print axioms transGen_swap
  ⟨TransGen.swap, TransGen.swap⟩

end TransGen

section ReflTransGen

open ReflTransGen

@[grind =]
theorem reflTransGen_iff_eq (h : ∀ b, ¬r a b) : ReflTransGen r a b ↔ b = a := by
#print axioms reflTransGen_iff_eq
  rw [cases_head_iff]; simp [h, eq_comm]

@[grind =]
theorem reflTransGen_iff_eq_or_transGen : ReflTransGen r a b ↔ b = a ∨ TransGen r a b := by
#print axioms reflTransGen_iff_eq_or_transGen
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | refl => exact Or.inl rfl
    | tail hac hcb => exact Or.inr (TransGen.tail' hac hcb)
  · rcases h with (rfl | h)
    · rfl
    · exact h.to_reflTransGen

theorem ReflTransGen.lift {p : β → β → Prop} {a b : α} (f : α → β)
#print axioms ReflTransGen.lift
    (h : ∀ a b, r a b → p (f a) (f b)) (hab : ReflTransGen r a b) : ReflTransGen p (f a) (f b) :=
  ReflTransGen.trans_induction_on hab (fun _ ↦ refl) (ReflTransGen.single ∘ h _ _) fun _ _ ↦ trans

theorem ReflTransGen.mono {p : α → α → Prop} : (∀ a b, r a b → p a b) →
#print axioms ReflTransGen.mono
    ReflTransGen r a b → ReflTransGen p a b :=
  ReflTransGen.lift id

@[grind =]
theorem reflTransGen_eq_self (refl : Reflexive r) (trans : Transitive r) : ReflTransGen r = r :=
#print axioms reflTransGen_eq_self
  funext fun a ↦ funext fun b ↦ propext <|
    ⟨fun h ↦ by
      induction h with
      | refl => apply refl
      | tail _ h₂ IH => exact trans IH h₂, single⟩

theorem reflexive_reflTransGen : Reflexive (ReflTransGen r) := fun _ ↦ refl
#print axioms reflexive_reflTransGen

theorem transitive_reflTransGen : Transitive (ReflTransGen r) := fun _ _ _ ↦ trans
#print axioms transitive_reflTransGen

instance : Trans r (ReflTransGen r) (ReflTransGen r) :=
  ⟨head⟩

instance : Trans (ReflTransGen r) r (ReflTransGen r) :=
  ⟨tail⟩

instance : Std.Refl (ReflTransGen r) :=
  ⟨@ReflTransGen.refl α r⟩

instance : IsTrans α (ReflTransGen r) :=
  ⟨@ReflTransGen.trans α r⟩

@[grind =]
theorem reflTransGen_idem : ReflTransGen (ReflTransGen r) = ReflTransGen r :=
#print axioms reflTransGen_idem
  reflTransGen_eq_self reflexive_reflTransGen transitive_reflTransGen

theorem ReflTransGen.lift' {p : β → β → Prop} {a b : α} (f : α → β)
#print axioms ReflTransGen.lift
    (h : ∀ a b, r a b → ReflTransGen p (f a) (f b))
    (hab : ReflTransGen r a b) : ReflTransGen p (f a) (f b) := by
  simpa [reflTransGen_idem] using hab.lift f h

theorem reflTransGen_closed {p : α → α → Prop} :
#print axioms reflTransGen_closed
    (∀ a b, r a b → ReflTransGen p a b) → ReflTransGen r a b → ReflTransGen p a b :=
  ReflTransGen.lift' id

theorem ReflTransGen.swap (h : ReflTransGen r b a) : ReflTransGen (swap r) a b := by
#print axioms ReflTransGen.swap
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.head hbc

theorem reflTransGen_swap : ReflTransGen (swap r) a b ↔ ReflTransGen r b a :=
#print axioms reflTransGen_swap
  ⟨ReflTransGen.swap, ReflTransGen.swap⟩

@[simp, grind =] lemma reflGen_transGen : ReflGen (TransGen r) = ReflTransGen r := by
  ext x y
  simp_rw [reflTransGen_iff_eq_or_transGen, reflGen_iff]

@[simp, grind =] lemma transGen_reflGen : TransGen (ReflGen r) = ReflTransGen r := by
  ext x y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [reflTransGen_idem]
      using TransGen.to_reflTransGen <| TransGen.mono (fun _ _ ↦ ReflGen.to_reflTransGen) h
  · obtain (rfl | h) := reflTransGen_iff_eq_or_transGen.mp h
    · exact .single .refl
    · exact TransGen.mono (fun _ _ ↦ .single) h

@[simp, grind =] lemma reflTransGen_reflGen : ReflTransGen (ReflGen r) = ReflTransGen r := by
  simp only [← transGen_reflGen, reflGen_eq_self reflexive_reflGen]

@[simp, grind =] lemma reflTransGen_transGen : ReflTransGen (TransGen r) = ReflTransGen r := by
  simp only [← reflGen_transGen, transGen_idem]

@[grind =]
lemma reflTransGen_eq_transGen (hr : Reflexive r) :
#print axioms reflTransGen_eq_transGen
    ReflTransGen r = TransGen r := by
  rw [← transGen_reflGen, reflGen_eq_self hr]

@[grind =]
lemma reflTransGen_eq_reflGen (hr : Transitive r) :
#print axioms reflTransGen_eq_reflGen
    ReflTransGen r = ReflGen r := by
  rw [← reflGen_transGen, transGen_eq_self hr]

end ReflTransGen

namespace EqvGen

variable (r)

theorem is_equivalence : Equivalence (@EqvGen α r) :=
#print axioms is_equivalence
  Equivalence.mk EqvGen.refl (EqvGen.symm _ _) (EqvGen.trans _ _ _)

/-- `EqvGen.setoid r` is the setoid generated by a relation `r`.

The motivation for this definition is that `Quot r` behaves like `Quotient (EqvGen.setoid r)`,
see for example `Quot.eqvGen_exact` and `Quot.eqvGen_sound`. -/
def setoid : Setoid α :=
  Setoid.mk _ (EqvGen.is_equivalence r)

theorem mono {r p : α → α → Prop} (hrp : ∀ a b, r a b → p a b) (h : EqvGen r a b) :
#print axioms mono
    EqvGen p a b := by
  induction h with
  | rel a b h => exact EqvGen.rel _ _ (hrp _ _ h)
  | refl => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ hab hbc => exact EqvGen.trans _ _ _ hab hbc

end EqvGen

/-- The join of a relation on a single type is a new relation for which
pairs of terms are related if there is a third term they are both
related to.  For example, if `r` is a relation representing rewrites
in a term rewriting system, then *confluence* is the property that if
`a` rewrites to both `b` and `c`, then `join r` relates `b` and `c`
(see `Relation.church_rosser`).
-/
def Join (r : α → α → Prop) : α → α → Prop := fun a b ↦ ∃ c, r a c ∧ r b c

section Join

open ReflTransGen ReflGen

/-- A sufficient condition for the Church-Rosser property. -/
theorem church_rosser (h : ∀ a b c, r a b → r a c → ∃ d, ReflGen r b d ∧ ReflTransGen r c d)
#print axioms church_rosser
    (hab : ReflTransGen r a b) (hac : ReflTransGen r a c) : Join (ReflTransGen r) b c := by
  induction hab with
  | refl => exact ⟨c, hac, refl⟩
  | @tail d e _ hde ih =>
    rcases ih with ⟨b, hdb, hcb⟩
    have : ∃ a, ReflTransGen r e a ∧ ReflGen r b a := by
      clear hcb
      induction hdb with
      | refl => exact ⟨e, refl, ReflGen.single hde⟩
      | @tail f b _ hfb ih =>
        rcases ih with ⟨a, hea, hfa⟩
        cases hfa with
        | refl => exact ⟨b, hea.tail hfb, ReflGen.refl⟩
        | single hfa =>
          rcases h _ _ _ hfb hfa with ⟨c, hbc, hac⟩
          exact ⟨c, hea.trans hac, hbc⟩
    rcases this with ⟨a, hea, hba⟩
    cases hba with
    | refl => exact ⟨b, hea, hcb⟩
    | single hba => exact ⟨a, hea, hcb.tail hba⟩


theorem join_of_single (h : Reflexive r) (hab : r a b) : Join r a b :=
#print axioms join_of_single
  ⟨b, hab, h b⟩

theorem symmetric_join : Symmetric (Join r) := fun _ _ ⟨c, hac, hcb⟩ ↦ ⟨c, hcb, hac⟩
#print axioms symmetric_join

theorem reflexive_join (h : Reflexive r) : Reflexive (Join r) := fun a ↦ ⟨a, h a, h a⟩
#print axioms reflexive_join

theorem transitive_join (ht : Transitive r) (h : ∀ a b c, r a b → r a c → Join r b c) :
#print axioms transitive_join
    Transitive (Join r) :=
  fun _ b _ ⟨x, hax, hbx⟩ ⟨y, hby, hcy⟩ ↦
  let ⟨z, hxz, hyz⟩ := h b x y hbx hby
  ⟨z, ht hax hxz, ht hcy hyz⟩

theorem equivalence_join (hr : Reflexive r) (ht : Transitive r)
#print axioms equivalence_join
    (h : ∀ a b c, r a b → r a c → Join r b c) : Equivalence (Join r) :=
  ⟨reflexive_join hr, @symmetric_join _ _, @transitive_join _ _ ht h⟩

theorem equivalence_join_reflTransGen
#print axioms equivalence_join_reflTransGen
    (h : ∀ a b c, r a b → r a c → ∃ d, ReflGen r b d ∧ ReflTransGen r c d) :
    Equivalence (Join (ReflTransGen r)) :=
  equivalence_join reflexive_reflTransGen transitive_reflTransGen fun _ _ _ ↦ church_rosser h

theorem join_of_equivalence {r' : α → α → Prop} (hr : Equivalence r) (h : ∀ a b, r' a b → r a b) :
#print axioms join_of_equivalence
    Join r' a b → r a b
  | ⟨_, hac, hbc⟩ => hr.trans (h _ _ hac) (hr.symm <| h _ _ hbc)

theorem reflTransGen_of_transitive_reflexive {r' : α → α → Prop} (hr : Reflexive r)
#print axioms reflTransGen_of_transitive_reflexive
    (ht : Transitive r) (h : ∀ a b, r' a b → r a b) (h' : ReflTransGen r' a b) : r a b := by
  simpa [reflTransGen_eq_self hr ht] using ReflTransGen.mono h h'

@[deprecated (since := "2025-12-17")] alias reflTransGen_minimal :=
  reflTransGen_of_transitive_reflexive

theorem reflTransGen_of_equivalence {r' : α → α → Prop} (hr : Equivalence r) :
#print axioms reflTransGen_of_equivalence
    (∀ a b, r' a b → r a b) → ReflTransGen r' a b → r a b :=
  reflTransGen_of_transitive_reflexive hr.1 (fun _ _ _ ↦ hr.trans)

end Join

end Relation

section EqvGen

open Relation

variable {r : α → α → Prop} {a b : α}

theorem Quot.eqvGen_exact (H : Quot.mk r a = Quot.mk r b) : EqvGen r a b :=
#print axioms Quot.eqvGen_exact
  @Quotient.exact _ (EqvGen.setoid r) a b (congrArg
    (Quot.lift (Quotient.mk (EqvGen.setoid r)) (fun x y h ↦ Quot.sound (EqvGen.rel x y h))) H)

theorem Quot.eqvGen_sound (H : EqvGen r a b) : Quot.mk r a = Quot.mk r b :=
#print axioms Quot.eqvGen_sound
  EqvGen.rec
    (fun _ _ h ↦ Quot.sound h)
    (fun _ ↦ rfl)
    (fun _ _ _ IH ↦ Eq.symm IH)
    (fun _ _ _ _ _ IH₁ IH₂ ↦ Eq.trans IH₁ IH₂)
    H

theorem Equivalence.eqvGen_iff (h : Equivalence r) : EqvGen r a b ↔ r a b :=
#print axioms Equivalence.eqvGen_iff
  Iff.intro
    (by
      intro h
      induction h with
      | rel => assumption
      | refl => exact h.1 _
      | symm => apply h.symm; assumption
      | trans _ _ _ _ _ hab hbc => exact h.trans hab hbc)
    (EqvGen.rel a b)

theorem Equivalence.eqvGen_eq (h : Equivalence r) : EqvGen r = r :=
#print axioms Equivalence.eqvGen_eq
  funext fun _ ↦ funext fun _ ↦ propext <| h.eqvGen_iff

end EqvGen

#print axioms Std.Refl.reflexive
#print axioms Reflexive.rel_of_ne_imp
#print axioms Reflexive.ne_imp_iff
#print axioms reflexive_ne_imp_iff
#print axioms reflexive_iff_subrelation_eq
#print axioms irrefl_iff_subrelation_ne
#print axioms Symmetric.iff
#print axioms Symmetric.flip_eq
#print axioms Symmetric.swap_eq
#print axioms flip_eq_iff
#print axioms swap_eq_iff
#print axioms Reflexive.comap
#print axioms Symmetric.comap
#print axioms Transitive.comap
#print axioms Equivalence.comap
#print axioms Comp
#print axioms comp_eq_fun
#print axioms comp_eq
#print axioms fun_eq_comp
#print axioms eq_comp
#print axioms iff_comp
#print axioms comp_iff
#print axioms comp_assoc
#print axioms flip_comp
#print axioms Fibration
#print axioms _root_.Acc.of_fibration
#print axioms _root_.Acc.of_downward_closed
#print axioms Map
#print axioms map_apply
#print axioms map_apply_apply
#print axioms map_reflexive
#print axioms map_symmetric
#print axioms map_transitive
#print axioms map_equivalence
#print axioms map_mono
#print axioms le_onFun_map
#print axioms onFun_map_eq_of_injective
#print axioms map_onFun_le
#print axioms map_onFun_eq_of_surjective
#print axioms map_onFun_map_eq_map
#print axioms onFun_map_onFun_eq_onFun
#print axioms onFun_map_onFun_iff_onFun
#print axioms SymmGen
#print axioms to_reflTransGen
#print axioms mono
#print axioms of_rel
#print axioms of_rel_symm
#print axioms swap
#print axioms refl
#print axioms rfl
#print axioms symm
#print axioms decidableRel
#print axioms of_le
#print axioms of_ge
#print axioms trans
#print axioms single
#print axioms head
#print axioms symmetric
#print axioms cases_tail
#print axioms head_induction_on
#print axioms trans_induction_on
#print axioms cases_head
#print axioms cases_head_iff
#print axioms total_of_right_unique
#print axioms to_reflTransGen
#print axioms trans_left
#print axioms head'
#print axioms tail'
#print axioms head
#print axioms head_induction_on
#print axioms trans_induction_on
#print axioms trans_right
#print axioms tail'_iff
#print axioms head'_iff
#print axioms symmetric
#print axioms reflGen_eq_self
#print axioms reflexive_reflGen
#print axioms reflGen_minimal
#print axioms symmGen_swap
#print axioms symmGen_swap_apply
#print axioms symmGen_comm
#print axioms symmGen_of_total
#print axioms transGen_eq_self
#print axioms transitive_transGen
#print axioms transGen_idem
#print axioms TransGen.lift
#print axioms TransGen.lift'
#print axioms TransGen.closed
#print axioms TransGen.closed'
#print axioms TransGen.mono
#print axioms transGen_minimal
#print axioms TransGen.swap
#print axioms transGen_swap
#print axioms reflTransGen_iff_eq
#print axioms reflTransGen_iff_eq_or_transGen
#print axioms ReflTransGen.lift
#print axioms ReflTransGen.mono
#print axioms reflTransGen_eq_self
#print axioms reflexive_reflTransGen
#print axioms transitive_reflTransGen
#print axioms reflTransGen_idem
#print axioms ReflTransGen.lift'
#print axioms reflTransGen_closed
#print axioms ReflTransGen.swap
#print axioms reflTransGen_swap
#print axioms reflTransGen_eq_transGen
#print axioms reflTransGen_eq_reflGen
#print axioms is_equivalence
#print axioms setoid
#print axioms mono
#print axioms Join
#print axioms church_rosser
#print axioms join_of_single
#print axioms symmetric_join
#print axioms reflexive_join
#print axioms transitive_join
#print axioms equivalence_join
#print axioms equivalence_join_reflTransGen
#print axioms join_of_equivalence
#print axioms reflTransGen_of_transitive_reflexive
#print axioms reflTransGen_of_equivalence
#print axioms Quot.eqvGen_exact
#print axioms Quot.eqvGen_sound
#print axioms Equivalence.eqvGen_iff
#print axioms Equivalence.eqvGen_eq

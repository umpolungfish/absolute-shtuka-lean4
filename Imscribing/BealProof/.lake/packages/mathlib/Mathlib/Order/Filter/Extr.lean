/-
Copyright (c) 2019 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Minimum and maximum w.r.t. a filter and on a set

## Main Definitions

This file defines six predicates of the form `isAB`, where `A` is `Min`, `Max`, or `Extr`,
and `B` is `Filter` or `On`.

* `isMinFilter f l a` means that `f a ≤ f x` in some `l`-neighborhood of `a`;
* `isMaxFilter f l a` means that `f x ≤ f a` in some `l`-neighborhood of `a`;
* `isExtrFilter f l a` means `isMinFilter f l a` or `isMaxFilter f l a`.

Similar predicates with `on` suffix are particular cases for `l = 𝓟 s`.

## Main statements

### Change of the filter (set) argument

* `is*Filter.filter_mono` : replace the filter with a smaller one;
* `is*Filter.filter_inf` : replace a filter `l` with `l ⊓ l'`;
* `is*On.on_subset` : restrict to a smaller set;
* `is*Pn.inter` : replace a set `s` with `s ∩ t`.

### Composition

* `is**.comp_mono` : if `x` is an extremum for `f` and `g` is a monotone function,
  then `x` is an extremum for `g ∘ f`;
* `is**.comp_antitone` : similarly for the case of antitone `g`;
* `is**.bicomp_mono` : if `x` is an extremum of the same type for `f` and `g`
  and a binary operation `op` is monotone in both arguments, then `x` is an extremum
  of the same type for `fun x => op (f x) (g x)`.
* `is*Filter.comp_tendsto` : if `g x` is an extremum for `f` w.r.t. `l'` and `Tendsto g l l'`,
  then `x` is an extremum for `f ∘ g` w.r.t. `l`.
* `is*On.on_preimage` : if `g x` is an extremum for `f` on `s`, then `x` is an extremum
  for `f ∘ g` on `g ⁻¹' s`.

### Algebraic operations

* `is**.add` : if `x` is an extremum of the same type for two functions,
  then it is an extremum of the same type for their sum;
* `is**.neg` : if `x` is an extremum for `f`, then it is an extremum
  of the opposite type for `-f`;
* `is**.sub` : if `x` is a minimum for `f` and a maximum for `g`,
  then it is a minimum for `f - g` and a maximum for `g - f`;
* `is**.max`, `is**.min`, `is**.sup`, `is**.inf` : similarly for `is**.add`
  for pointwise `max`, `min`, `sup`, `inf`, respectively.


### Miscellaneous definitions

* `is**_const` : any point is both a minimum and maximum for a constant function;
* `isMin/Max*.isExt` : any minimum/maximum point is an extremum;
* `is**.dual`, `is**.undual`: conversion between codomains `α` and `dual α`;

## Missing features (TODO)

* Multiplication and division;
* `is**.bicompl` : if `x` is a minimum for `f`, `y` is a minimum for `g`, and `op` is a monotone
  binary operation, then `(x, y)` is a minimum for `uncurry (bicompl op f g)`. From this point
  of view, `is**.bicomp` is a composition
* It would be nice to have a tactic that specializes `comp_(anti)mono` or `bicomp_mono`
  based on a proof of monotonicity of a given (binary) function. The tactic should maintain a `meta`
  list of known (anti)monotone (binary) functions with their names, as well as a list of special
  types of filters, and define the missing lemmas once one of these two lists grows.
-/

@[expose] public section


universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

open Set Filter Relator

section Preorder

variable [Preorder β] [Preorder γ]
variable (f : α → β) (s : Set α) (l : Filter α) (a : α)

/-! ### Definitions -/


/-- `IsMinFilter f l a` means that `f a ≤ f x` for all `x` in some `l`-neighborhood of `a` -/
def IsMinFilter : Prop :=
  ∀ᶠ x in l, f a ≤ f x

/-- `is_maxFilter f l a` means that `f x ≤ f a` for all `x` in some `l`-neighborhood of `a` -/
def IsMaxFilter : Prop :=
  ∀ᶠ x in l, f x ≤ f a

/-- `IsExtrFilter f l a` means `IsMinFilter f l a` or `IsMaxFilter f l a` -/
def IsExtrFilter : Prop :=
  IsMinFilter f l a ∨ IsMaxFilter f l a

/-- `IsMinOn f s a` means that `f a ≤ f x` for all `x ∈ s`. Note that we do not assume `a ∈ s`. -/
def IsMinOn :=
  IsMinFilter f (𝓟 s) a

/-- `IsMaxOn f s a` means that `f x ≤ f a` for all `x ∈ s`. Note that we do not assume `a ∈ s`. -/
def IsMaxOn :=
  IsMaxFilter f (𝓟 s) a

/-- `IsExtrOn f s a` means `IsMinOn f s a` or `IsMaxOn f s a` -/
def IsExtrOn : Prop :=
  IsExtrFilter f (𝓟 s) a

variable {f s a l} {t : Set α} {l' : Filter α}

theorem IsExtrOn.elim {p : Prop} : IsExtrOn f s a → (IsMinOn f s a → p) → (IsMaxOn f s a → p) → p :=
#print axioms IsExtrOn.elim
  Or.elim

theorem isMinOn_iff : IsMinOn f s a ↔ ∀ x ∈ s, f a ≤ f x :=
#print axioms isMinOn_iff
  Iff.rfl

theorem isMaxOn_iff : IsMaxOn f s a ↔ ∀ x ∈ s, f x ≤ f a :=
#print axioms isMaxOn_iff
  Iff.rfl

theorem isMinOn_univ_iff : IsMinOn f univ a ↔ ∀ x, f a ≤ f x :=
#print axioms isMinOn_univ_iff
  univ_subset_iff.trans eq_univ_iff_forall

theorem isMaxOn_univ_iff : IsMaxOn f univ a ↔ ∀ x, f x ≤ f a :=
#print axioms isMaxOn_univ_iff
  univ_subset_iff.trans eq_univ_iff_forall

theorem IsMinOn.bddBelow (h : IsMinOn f s a) :
#print axioms IsMinOn.bddBelow
    BddBelow (f '' s) :=
  ⟨f a, by simpa [mem_lowerBounds] using h⟩

theorem IsMinOn.isGLB (ha : a ∈ s) (hfsa : IsMinOn f s a) :
#print axioms IsMinOn.isGLB
    IsGLB {f x | x ∈ s} (f a) := by
  rw [isGLB_iff_le_iff]
  intro b
  simp only [mem_lowerBounds, mem_setOf_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun hba x hx ↦ le_trans hba (hfsa hx), fun hb ↦ hb a ha⟩

theorem IsMaxOn.isLUB (ha : a ∈ s) (hfsa : IsMaxOn f s a) :
#print axioms IsMaxOn.isLUB
    IsLUB {f x | x ∈ s} (f a) :=
  IsMinOn.isGLB (α := αᵒᵈ) (β := βᵒᵈ) ha hfsa

theorem IsMaxOn.bddAbove (h : IsMaxOn f s a) :
#print axioms IsMaxOn.bddAbove
    BddAbove (f '' s) :=
  ⟨f a, by simpa [mem_upperBounds] using h⟩

theorem IsMinFilter.tendsto_principal_Ici (h : IsMinFilter f l a) : Tendsto f l (𝓟 <| Ici (f a)) :=
#print axioms IsMinFilter.tendsto_principal_Ici
  tendsto_principal.2 h

theorem IsMaxFilter.tendsto_principal_Iic (h : IsMaxFilter f l a) : Tendsto f l (𝓟 <| Iic (f a)) :=
#print axioms IsMaxFilter.tendsto_principal_Iic
  tendsto_principal.2 h

/-! ### Conversion to `IsExtr*` -/


theorem IsMinFilter.isExtr : IsMinFilter f l a → IsExtrFilter f l a :=
#print axioms IsMinFilter.isExtr
  Or.inl

theorem IsMaxFilter.isExtr : IsMaxFilter f l a → IsExtrFilter f l a :=
#print axioms IsMaxFilter.isExtr
  Or.inr

theorem IsMinOn.isExtr (h : IsMinOn f s a) : IsExtrOn f s a :=
#print axioms IsMinOn.isExtr
  IsMinFilter.isExtr h

theorem IsMaxOn.isExtr (h : IsMaxOn f s a) : IsExtrOn f s a :=
#print axioms IsMaxOn.isExtr
  IsMaxFilter.isExtr h

/-! ### Constant function -/


theorem isMinFilter_const {b : β} : IsMinFilter (fun _ => b) l a :=
#print axioms isMinFilter_const
  univ_mem' fun _ => le_rfl

theorem isMaxFilter_const {b : β} : IsMaxFilter (fun _ => b) l a :=
#print axioms isMaxFilter_const
  univ_mem' fun _ => le_rfl

theorem isExtrFilter_const {b : β} : IsExtrFilter (fun _ => b) l a :=
#print axioms isExtrFilter_const
  isMinFilter_const.isExtr

theorem isMinOn_const {b : β} : IsMinOn (fun _ => b) s a :=
#print axioms isMinOn_const
  isMinFilter_const

theorem isMaxOn_const {b : β} : IsMaxOn (fun _ => b) s a :=
#print axioms isMaxOn_const
  isMaxFilter_const

theorem isExtrOn_const {b : β} : IsExtrOn (fun _ => b) s a :=
#print axioms isExtrOn_const
  isExtrFilter_const

/-- If `f` has a minimum and a maximum both given by `f a` along the filter `l`, then it is
eventually equal to `f a` along the filter. -/
lemma eventuallyEq_of_isMinFilter_of_isMaxFilter {β : Type*} [PartialOrder β] {f : α → β}
#print axioms eventuallyEq_of_isMinFilter_of_isMaxFilter
    (h₁ : IsMinFilter f l a) (h₂ : IsMaxFilter f l a) : f =ᶠ[l] (fun _ ↦ f a) := by
  filter_upwards [h₁, h₂] using by grind

/-! ### Order dual -/


open OrderDual (toDual)

theorem isMinFilter_dual_iff : IsMinFilter (toDual ∘ f) l a ↔ IsMaxFilter f l a :=
#print axioms isMinFilter_dual_iff
  Iff.rfl

theorem isMaxFilter_dual_iff : IsMaxFilter (toDual ∘ f) l a ↔ IsMinFilter f l a :=
#print axioms isMaxFilter_dual_iff
  Iff.rfl

theorem isExtrFilter_dual_iff : IsExtrFilter (toDual ∘ f) l a ↔ IsExtrFilter f l a :=
#print axioms isExtrFilter_dual_iff
  or_comm

alias ⟨IsMinFilter.undual, IsMaxFilter.dual⟩ := isMinFilter_dual_iff

alias ⟨IsMaxFilter.undual, IsMinFilter.dual⟩ := isMaxFilter_dual_iff

alias ⟨IsExtrFilter.undual, IsExtrFilter.dual⟩ := isExtrFilter_dual_iff

theorem isMinOn_dual_iff : IsMinOn (toDual ∘ f) s a ↔ IsMaxOn f s a :=
#print axioms isMinOn_dual_iff
  Iff.rfl

theorem isMaxOn_dual_iff : IsMaxOn (toDual ∘ f) s a ↔ IsMinOn f s a :=
#print axioms isMaxOn_dual_iff
  Iff.rfl

theorem isExtrOn_dual_iff : IsExtrOn (toDual ∘ f) s a ↔ IsExtrOn f s a :=
#print axioms isExtrOn_dual_iff
  or_comm

alias ⟨IsMinOn.undual, IsMaxOn.dual⟩ := isMinOn_dual_iff

alias ⟨IsMaxOn.undual, IsMinOn.dual⟩ := isMaxOn_dual_iff

alias ⟨IsExtrOn.undual, IsExtrOn.dual⟩ := isExtrOn_dual_iff

/-! ### Operations on the filter/set -/


theorem IsMinFilter.filter_mono (h : IsMinFilter f l a) (hl : l' ≤ l) : IsMinFilter f l' a :=
#print axioms IsMinFilter.filter_mono
  hl h

theorem IsMaxFilter.filter_mono (h : IsMaxFilter f l a) (hl : l' ≤ l) : IsMaxFilter f l' a :=
#print axioms IsMaxFilter.filter_mono
  hl h

theorem IsExtrFilter.filter_mono (h : IsExtrFilter f l a) (hl : l' ≤ l) : IsExtrFilter f l' a :=
#print axioms IsExtrFilter.filter_mono
  h.elim (fun h => (h.filter_mono hl).isExtr) fun h => (h.filter_mono hl).isExtr

theorem IsMinFilter.filter_inf (h : IsMinFilter f l a) (l') : IsMinFilter f (l ⊓ l') a :=
#print axioms IsMinFilter.filter_inf
  h.filter_mono inf_le_left

theorem IsMaxFilter.filter_inf (h : IsMaxFilter f l a) (l') : IsMaxFilter f (l ⊓ l') a :=
#print axioms IsMaxFilter.filter_inf
  h.filter_mono inf_le_left

theorem IsExtrFilter.filter_inf (h : IsExtrFilter f l a) (l') : IsExtrFilter f (l ⊓ l') a :=
#print axioms IsExtrFilter.filter_inf
  h.filter_mono inf_le_left

theorem IsMinOn.on_subset (hf : IsMinOn f t a) (h : s ⊆ t) : IsMinOn f s a :=
#print axioms IsMinOn.on_subset
  hf.filter_mono <| principal_mono.2 h

theorem IsMaxOn.on_subset (hf : IsMaxOn f t a) (h : s ⊆ t) : IsMaxOn f s a :=
#print axioms IsMaxOn.on_subset
  hf.filter_mono <| principal_mono.2 h

theorem IsExtrOn.on_subset (hf : IsExtrOn f t a) (h : s ⊆ t) : IsExtrOn f s a :=
#print axioms IsExtrOn.on_subset
  hf.filter_mono <| principal_mono.2 h

theorem IsMinOn.inter (hf : IsMinOn f s a) (t) : IsMinOn f (s ∩ t) a :=
#print axioms IsMinOn.inter
  hf.on_subset inter_subset_left

theorem IsMaxOn.inter (hf : IsMaxOn f s a) (t) : IsMaxOn f (s ∩ t) a :=
#print axioms IsMaxOn.inter
  hf.on_subset inter_subset_left

theorem IsExtrOn.inter (hf : IsExtrOn f s a) (t) : IsExtrOn f (s ∩ t) a :=
#print axioms IsExtrOn.inter
  hf.on_subset inter_subset_left

/-! ### Composition with (anti)monotone functions -/


theorem IsMinFilter.comp_mono (hf : IsMinFilter f l a) {g : β → γ} (hg : Monotone g) :
#print axioms IsMinFilter.comp_mono
    IsMinFilter (g ∘ f) l a :=
  mem_of_superset hf fun _x hx => hg hx

theorem IsMaxFilter.comp_mono (hf : IsMaxFilter f l a) {g : β → γ} (hg : Monotone g) :
#print axioms IsMaxFilter.comp_mono
    IsMaxFilter (g ∘ f) l a :=
  mem_of_superset hf fun _x hx => hg hx

theorem IsExtrFilter.comp_mono (hf : IsExtrFilter f l a) {g : β → γ} (hg : Monotone g) :
#print axioms IsExtrFilter.comp_mono
    IsExtrFilter (g ∘ f) l a :=
  hf.elim (fun hf => (hf.comp_mono hg).isExtr) fun hf => (hf.comp_mono hg).isExtr

theorem IsMinFilter.comp_antitone (hf : IsMinFilter f l a) {g : β → γ} (hg : Antitone g) :
#print axioms IsMinFilter.comp_antitone
    IsMaxFilter (g ∘ f) l a :=
  hf.dual.comp_mono fun _ _ h => hg h

theorem IsMaxFilter.comp_antitone (hf : IsMaxFilter f l a) {g : β → γ} (hg : Antitone g) :
#print axioms IsMaxFilter.comp_antitone
    IsMinFilter (g ∘ f) l a :=
  hf.dual.comp_mono fun _ _ h => hg h

theorem IsExtrFilter.comp_antitone (hf : IsExtrFilter f l a) {g : β → γ} (hg : Antitone g) :
#print axioms IsExtrFilter.comp_antitone
    IsExtrFilter (g ∘ f) l a :=
  hf.dual.comp_mono fun _ _ h => hg h

theorem IsMinOn.comp_mono (hf : IsMinOn f s a) {g : β → γ} (hg : Monotone g) :
#print axioms IsMinOn.comp_mono
    IsMinOn (g ∘ f) s a :=
  IsMinFilter.comp_mono hf hg

theorem IsMaxOn.comp_mono (hf : IsMaxOn f s a) {g : β → γ} (hg : Monotone g) :
#print axioms IsMaxOn.comp_mono
    IsMaxOn (g ∘ f) s a :=
  IsMaxFilter.comp_mono hf hg

theorem IsExtrOn.comp_mono (hf : IsExtrOn f s a) {g : β → γ} (hg : Monotone g) :
#print axioms IsExtrOn.comp_mono
    IsExtrOn (g ∘ f) s a :=
  IsExtrFilter.comp_mono hf hg

theorem IsMinOn.comp_antitone (hf : IsMinOn f s a) {g : β → γ} (hg : Antitone g) :
#print axioms IsMinOn.comp_antitone
    IsMaxOn (g ∘ f) s a :=
  IsMinFilter.comp_antitone hf hg

theorem IsMaxOn.comp_antitone (hf : IsMaxOn f s a) {g : β → γ} (hg : Antitone g) :
#print axioms IsMaxOn.comp_antitone
    IsMinOn (g ∘ f) s a :=
  IsMaxFilter.comp_antitone hf hg

theorem IsExtrOn.comp_antitone (hf : IsExtrOn f s a) {g : β → γ} (hg : Antitone g) :
#print axioms IsExtrOn.comp_antitone
    IsExtrOn (g ∘ f) s a :=
  IsExtrFilter.comp_antitone hf hg

theorem IsMinFilter.bicomp_mono [Preorder δ] {op : β → γ → δ}
#print axioms IsMinFilter.bicomp_mono
    (hop : ((· ≤ ·) ⇒ (· ≤ ·) ⇒ (· ≤ ·)) op op) (hf : IsMinFilter f l a) {g : α → γ}
    (hg : IsMinFilter g l a) : IsMinFilter (fun x => op (f x) (g x)) l a :=
  mem_of_superset (inter_mem hf hg) fun _x ⟨hfx, hgx⟩ => hop hfx hgx

theorem IsMaxFilter.bicomp_mono [Preorder δ] {op : β → γ → δ}
#print axioms IsMaxFilter.bicomp_mono
    (hop : ((· ≤ ·) ⇒ (· ≤ ·) ⇒ (· ≤ ·)) op op) (hf : IsMaxFilter f l a) {g : α → γ}
    (hg : IsMaxFilter g l a) : IsMaxFilter (fun x => op (f x) (g x)) l a :=
  mem_of_superset (inter_mem hf hg) fun _x ⟨hfx, hgx⟩ => hop hfx hgx

-- No `Extr` version because we need `hf` and `hg` to be of the same kind
theorem IsMinOn.bicomp_mono [Preorder δ] {op : β → γ → δ}
#print axioms IsMinOn.bicomp_mono
    (hop : ((· ≤ ·) ⇒ (· ≤ ·) ⇒ (· ≤ ·)) op op) (hf : IsMinOn f s a) {g : α → γ}
    (hg : IsMinOn g s a) : IsMinOn (fun x => op (f x) (g x)) s a :=
  IsMinFilter.bicomp_mono hop hf hg

theorem IsMaxOn.bicomp_mono [Preorder δ] {op : β → γ → δ}
#print axioms IsMaxOn.bicomp_mono
    (hop : ((· ≤ ·) ⇒ (· ≤ ·) ⇒ (· ≤ ·)) op op) (hf : IsMaxOn f s a) {g : α → γ}
    (hg : IsMaxOn g s a) : IsMaxOn (fun x => op (f x) (g x)) s a :=
  IsMaxFilter.bicomp_mono hop hf hg

/-! ### Composition with `Tendsto` -/


theorem IsMinFilter.comp_tendsto {g : δ → α} {l' : Filter δ} {b : δ} (hf : IsMinFilter f l (g b))
#print axioms IsMinFilter.comp_tendsto
    (hg : Tendsto g l' l) : IsMinFilter (f ∘ g) l' b :=
  hg hf

theorem IsMaxFilter.comp_tendsto {g : δ → α} {l' : Filter δ} {b : δ} (hf : IsMaxFilter f l (g b))
#print axioms IsMaxFilter.comp_tendsto
    (hg : Tendsto g l' l) : IsMaxFilter (f ∘ g) l' b :=
  hg hf

theorem IsExtrFilter.comp_tendsto {g : δ → α} {l' : Filter δ} {b : δ} (hf : IsExtrFilter f l (g b))
#print axioms IsExtrFilter.comp_tendsto
    (hg : Tendsto g l' l) : IsExtrFilter (f ∘ g) l' b :=
  hf.elim (fun hf => (hf.comp_tendsto hg).isExtr) fun hf => (hf.comp_tendsto hg).isExtr

theorem IsMinOn.on_preimage (g : δ → α) {b : δ} (hf : IsMinOn f s (g b)) :
#print axioms IsMinOn.on_preimage
    IsMinOn (f ∘ g) (g ⁻¹' s) b :=
  hf.comp_tendsto (tendsto_principal_principal.mpr <| Subset.refl _)

theorem IsMaxOn.on_preimage (g : δ → α) {b : δ} (hf : IsMaxOn f s (g b)) :
#print axioms IsMaxOn.on_preimage
    IsMaxOn (f ∘ g) (g ⁻¹' s) b :=
  hf.comp_tendsto (tendsto_principal_principal.mpr <| Subset.refl _)

theorem IsExtrOn.on_preimage (g : δ → α) {b : δ} (hf : IsExtrOn f s (g b)) :
#print axioms IsExtrOn.on_preimage
    IsExtrOn (f ∘ g) (g ⁻¹' s) b :=
  hf.elim (fun hf => (hf.on_preimage g).isExtr) fun hf => (hf.on_preimage g).isExtr

theorem IsMinOn.comp_mapsTo {t : Set δ} {g : δ → α} {b : δ} (hf : IsMinOn f s a) (hg : MapsTo g t s)
#print axioms IsMinOn.comp_mapsTo
    (ha : g b = a) : IsMinOn (f ∘ g) t b := fun y hy => by
  simpa only [ha, (· ∘ ·)] using hf (hg hy)

theorem IsMaxOn.comp_mapsTo {t : Set δ} {g : δ → α} {b : δ} (hf : IsMaxOn f s a) (hg : MapsTo g t s)
#print axioms IsMaxOn.comp_mapsTo
    (ha : g b = a) : IsMaxOn (f ∘ g) t b :=
  hf.dual.comp_mapsTo hg ha

theorem IsExtrOn.comp_mapsTo {t : Set δ} {g : δ → α} {b : δ} (hf : IsExtrOn f s a)
#print axioms IsExtrOn.comp_mapsTo
    (hg : MapsTo g t s) (ha : g b = a) : IsExtrOn (f ∘ g) t b :=
  hf.elim (fun h => Or.inl <| h.comp_mapsTo hg ha) fun h => Or.inr <| h.comp_mapsTo hg ha

end Preorder

/-! ### Pointwise addition -/


section OrderedAddCommMonoid

variable [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
  {f g : α → β} {a : α} {s : Set α} {l : Filter α}

theorem IsMinFilter.add (hf : IsMinFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMinFilter.add
    IsMinFilter (fun x => f x + g x) l a :=
  show IsMinFilter (fun x => f x + g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => add_le_add hx hy) hg

theorem IsMaxFilter.add (hf : IsMaxFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMaxFilter.add
    IsMaxFilter (fun x => f x + g x) l a :=
  show IsMaxFilter (fun x => f x + g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => add_le_add hx hy) hg

theorem IsMinOn.add (hf : IsMinOn f s a) (hg : IsMinOn g s a) : IsMinOn (fun x => f x + g x) s a :=
#print axioms IsMinOn.add
  IsMinFilter.add hf hg

theorem IsMaxOn.add (hf : IsMaxOn f s a) (hg : IsMaxOn g s a) : IsMaxOn (fun x => f x + g x) s a :=
#print axioms IsMaxOn.add
  IsMaxFilter.add hf hg

end OrderedAddCommMonoid

/-! ### Pointwise negation and subtraction -/


section OrderedAddCommGroup

variable [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
  {f g : α → β} {a : α} {s : Set α} {l : Filter α}

theorem IsMinFilter.neg (hf : IsMinFilter f l a) : IsMaxFilter (fun x => -f x) l a :=
#print axioms IsMinFilter.neg
  hf.comp_antitone fun _x _y hx => neg_le_neg hx

theorem IsMaxFilter.neg (hf : IsMaxFilter f l a) : IsMinFilter (fun x => -f x) l a :=
#print axioms IsMaxFilter.neg
  hf.comp_antitone fun _x _y hx => neg_le_neg hx

theorem IsExtrFilter.neg (hf : IsExtrFilter f l a) : IsExtrFilter (fun x => -f x) l a :=
#print axioms IsExtrFilter.neg
  hf.elim (fun hf => hf.neg.isExtr) fun hf => hf.neg.isExtr

theorem IsMinOn.neg (hf : IsMinOn f s a) : IsMaxOn (fun x => -f x) s a :=
#print axioms IsMinOn.neg
  hf.comp_antitone fun _x _y hx => neg_le_neg hx

theorem IsMaxOn.neg (hf : IsMaxOn f s a) : IsMinOn (fun x => -f x) s a :=
#print axioms IsMaxOn.neg
  hf.comp_antitone fun _x _y hx => neg_le_neg hx

theorem IsExtrOn.neg (hf : IsExtrOn f s a) : IsExtrOn (fun x => -f x) s a :=
#print axioms IsExtrOn.neg
  hf.elim (fun hf => hf.neg.isExtr) fun hf => hf.neg.isExtr

theorem IsMinFilter.sub (hf : IsMinFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMinFilter.sub
    IsMinFilter (fun x => f x - g x) l a := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsMaxFilter.sub (hf : IsMaxFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMaxFilter.sub
    IsMaxFilter (fun x => f x - g x) l a := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsMinOn.sub (hf : IsMinOn f s a) (hg : IsMaxOn g s a) :
#print axioms IsMinOn.sub
    IsMinOn (fun x => f x - g x) s a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsMaxOn.sub (hf : IsMaxOn f s a) (hg : IsMinOn g s a) :
#print axioms IsMaxOn.sub
    IsMaxOn (fun x => f x - g x) s a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end OrderedAddCommGroup

/-! ### Pointwise `sup`/`inf` -/


section SemilatticeSup

variable [SemilatticeSup β] {f g : α → β} {a : α} {s : Set α} {l : Filter α}

theorem IsMinFilter.sup (hf : IsMinFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMinFilter.sup
    IsMinFilter (fun x => f x ⊔ g x) l a :=
  show IsMinFilter (fun x => f x ⊔ g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => sup_le_sup hx hy) hg

theorem IsMaxFilter.sup (hf : IsMaxFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMaxFilter.sup
    IsMaxFilter (fun x => f x ⊔ g x) l a :=
  show IsMaxFilter (fun x => f x ⊔ g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => sup_le_sup hx hy) hg

theorem IsMinOn.sup (hf : IsMinOn f s a) (hg : IsMinOn g s a) : IsMinOn (fun x => f x ⊔ g x) s a :=
#print axioms IsMinOn.sup
  IsMinFilter.sup hf hg

theorem IsMaxOn.sup (hf : IsMaxOn f s a) (hg : IsMaxOn g s a) : IsMaxOn (fun x => f x ⊔ g x) s a :=
#print axioms IsMaxOn.sup
  IsMaxFilter.sup hf hg

end SemilatticeSup

section SemilatticeInf

variable [SemilatticeInf β] {f g : α → β} {a : α} {s : Set α} {l : Filter α}

theorem IsMinFilter.inf (hf : IsMinFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMinFilter.inf
    IsMinFilter (fun x => f x ⊓ g x) l a :=
  show IsMinFilter (fun x => f x ⊓ g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => inf_le_inf hx hy) hg

theorem IsMaxFilter.inf (hf : IsMaxFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMaxFilter.inf
    IsMaxFilter (fun x => f x ⊓ g x) l a :=
  show IsMaxFilter (fun x => f x ⊓ g x) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => inf_le_inf hx hy) hg

theorem IsMinOn.inf (hf : IsMinOn f s a) (hg : IsMinOn g s a) : IsMinOn (fun x => f x ⊓ g x) s a :=
#print axioms IsMinOn.inf
  IsMinFilter.inf hf hg

theorem IsMaxOn.inf (hf : IsMaxOn f s a) (hg : IsMaxOn g s a) : IsMaxOn (fun x => f x ⊓ g x) s a :=
#print axioms IsMaxOn.inf
  IsMaxFilter.inf hf hg

end SemilatticeInf

/-! ### Pointwise `min`/`max` -/


section LinearOrder

variable [LinearOrder β] {f g : α → β} {a : α} {s : Set α} {l : Filter α}

theorem IsMinFilter.min (hf : IsMinFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMinFilter.min
    IsMinFilter (fun x => min (f x) (g x)) l a :=
  show IsMinFilter (fun x => Min.min (f x) (g x)) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => min_le_min hx hy) hg

theorem IsMaxFilter.min (hf : IsMaxFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMaxFilter.min
    IsMaxFilter (fun x => min (f x) (g x)) l a :=
  show IsMaxFilter (fun x => Min.min (f x) (g x)) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => min_le_min hx hy) hg

theorem IsMinOn.min (hf : IsMinOn f s a) (hg : IsMinOn g s a) :
#print axioms IsMinOn.min
    IsMinOn (fun x => min (f x) (g x)) s a :=
  IsMinFilter.min hf hg

theorem IsMaxOn.min (hf : IsMaxOn f s a) (hg : IsMaxOn g s a) :
#print axioms IsMaxOn.min
    IsMaxOn (fun x => min (f x) (g x)) s a :=
  IsMaxFilter.min hf hg

theorem IsMinFilter.max (hf : IsMinFilter f l a) (hg : IsMinFilter g l a) :
#print axioms IsMinFilter.max
    IsMinFilter (fun x => max (f x) (g x)) l a :=
  show IsMinFilter (fun x => Max.max (f x) (g x)) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => max_le_max hx hy) hg

theorem IsMaxFilter.max (hf : IsMaxFilter f l a) (hg : IsMaxFilter g l a) :
#print axioms IsMaxFilter.max
    IsMaxFilter (fun x => max (f x) (g x)) l a :=
  show IsMaxFilter (fun x => Max.max (f x) (g x)) l a from
    hf.bicomp_mono (fun _x _x' hx _y _y' hy => max_le_max hx hy) hg

theorem IsMinOn.max (hf : IsMinOn f s a) (hg : IsMinOn g s a) :
#print axioms IsMinOn.max
    IsMinOn (fun x => max (f x) (g x)) s a :=
  IsMinFilter.max hf hg

theorem IsMaxOn.max (hf : IsMaxOn f s a) (hg : IsMaxOn g s a) :
#print axioms IsMaxOn.max
    IsMaxOn (fun x => max (f x) (g x)) s a :=
  IsMaxFilter.max hf hg

end LinearOrder

section Eventually

/-! ### Relation with `eventually` comparisons of two functions -/


theorem Filter.EventuallyLE.isMaxFilter {α β : Type*} [Preorder β] {f g : α → β} {a : α}
#print axioms Filter.EventuallyLE.isMaxFilter
    {l : Filter α} (hle : g ≤ᶠ[l] f) (hfga : f a = g a) (h : IsMaxFilter f l a) :
    IsMaxFilter g l a := by
  refine hle.mp (h.mono fun x hf hgf => ?_)
  rw [← hfga]
  exact le_trans hgf hf

theorem IsMaxFilter.congr {α β : Type*} [Preorder β] {f g : α → β} {a : α} {l : Filter α}
#print axioms IsMaxFilter.congr
    (h : IsMaxFilter f l a) (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsMaxFilter g l a :=
  heq.symm.le.isMaxFilter hfga h

theorem Filter.EventuallyEq.isMaxFilter_iff {α β : Type*} [Preorder β] {f g : α → β} {a : α}
#print axioms Filter.EventuallyEq.isMaxFilter_iff
    {l : Filter α} (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsMaxFilter f l a ↔ IsMaxFilter g l a :=
  ⟨fun h => h.congr heq hfga, fun h => h.congr heq.symm hfga.symm⟩

theorem Filter.EventuallyLE.isMinFilter {α β : Type*} [Preorder β] {f g : α → β} {a : α}
#print axioms Filter.EventuallyLE.isMinFilter
    {l : Filter α} (hle : f ≤ᶠ[l] g) (hfga : f a = g a) (h : IsMinFilter f l a) :
    IsMinFilter g l a :=
  @Filter.EventuallyLE.isMaxFilter _ βᵒᵈ _ _ _ _ _ hle hfga h

theorem IsMinFilter.congr {α β : Type*} [Preorder β] {f g : α → β} {a : α} {l : Filter α}
#print axioms IsMinFilter.congr
    (h : IsMinFilter f l a) (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsMinFilter g l a :=
  heq.le.isMinFilter hfga h

theorem Filter.EventuallyEq.isMinFilter_iff {α β : Type*} [Preorder β] {f g : α → β} {a : α}
#print axioms Filter.EventuallyEq.isMinFilter_iff
    {l : Filter α} (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsMinFilter f l a ↔ IsMinFilter g l a :=
  ⟨fun h => h.congr heq hfga, fun h => h.congr heq.symm hfga.symm⟩

theorem IsExtrFilter.congr {α β : Type*} [Preorder β] {f g : α → β} {a : α} {l : Filter α}
#print axioms IsExtrFilter.congr
    (h : IsExtrFilter f l a) (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsExtrFilter g l a := by
  rw [IsExtrFilter] at *
  rwa [← heq.isMaxFilter_iff hfga, ← heq.isMinFilter_iff hfga]

theorem Filter.EventuallyEq.isExtrFilter_iff {α β : Type*} [Preorder β] {f g : α → β} {a : α}
#print axioms Filter.EventuallyEq.isExtrFilter_iff
    {l : Filter α} (heq : f =ᶠ[l] g) (hfga : f a = g a) : IsExtrFilter f l a ↔ IsExtrFilter g l a :=
  ⟨fun h => h.congr heq hfga, fun h => h.congr heq.symm hfga.symm⟩

end Eventually

/-! ### `isMaxOn`/`isMinOn` imply `ciSup`/`ciInf` -/


section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder α] {f : β → α} {s : Set β} {x₀ : β}

theorem IsMaxOn.iSup_eq (hx₀ : x₀ ∈ s) (h : IsMaxOn f s x₀) : ⨆ x : s, f x = f x₀ :=
#print axioms IsMaxOn.iSup_eq
  haveI : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun x => h x.2) fun _w hw => ⟨⟨x₀, hx₀⟩, hw⟩

theorem IsMinOn.iInf_eq (hx₀ : x₀ ∈ s) (h : IsMinOn f s x₀) : ⨅ x : s, f x = f x₀ :=
#print axioms IsMinOn.iInf_eq
  @IsMaxOn.iSup_eq αᵒᵈ β _ _ _ _ hx₀ h

end ConditionallyCompleteLinearOrder

/-! ### Value of `Finset.sup` / `Finset.inf` -/

section SemilatticeSup

variable [SemilatticeSup β] [OrderBot β] {D : α → β} {s : Finset α}

theorem sup_eq_of_isMaxOn {a : α} (hmem : a ∈ s) (hmax : IsMaxOn D s a) : s.sup D = D a :=
#print axioms sup_eq_of_isMaxOn
  (Finset.sup_le hmax).antisymm (Finset.le_sup hmem)

theorem sup_eq_of_max [Nonempty α] {b : β} (hb : b ∈ Set.range D) (hmem : D.invFun b ∈ s)
#print axioms sup_eq_of_max
    (hmax : ∀ a ∈ s, D a ≤ b) : s.sup D = b := by
  obtain ⟨a, rfl⟩ := hb
  rw [← Function.apply_invFun_apply (f := D)]
  apply sup_eq_of_isMaxOn hmem; intro
  rw [Function.apply_invFun_apply (f := D)]; apply hmax

end SemilatticeSup

section SemilatticeInf

variable [SemilatticeInf β] [OrderTop β] {D : α → β} {s : Finset α}

theorem inf_eq_of_isMinOn {a : α} (hmem : a ∈ s) (hmax : IsMinOn D s a) : s.inf D = D a :=
#print axioms inf_eq_of_isMinOn
  sup_eq_of_isMaxOn (α := αᵒᵈ) (β := βᵒᵈ) hmem hmax.dual

theorem inf_eq_of_min [Nonempty α] {b : β} (hb : b ∈ Set.range D) (hmem : D.invFun b ∈ s)
#print axioms inf_eq_of_min
    (hmin : ∀ a ∈ s, b ≤ D a) : s.inf D = b :=
  sup_eq_of_max (α := αᵒᵈ) (β := βᵒᵈ) hb hmem hmin

end SemilatticeInf

#print axioms IsMinFilter
#print axioms IsMaxFilter
#print axioms IsExtrFilter
#print axioms IsMinOn
#print axioms IsMaxOn
#print axioms IsExtrOn
#print axioms IsExtrOn.elim
#print axioms isMinOn_iff
#print axioms isMaxOn_iff
#print axioms isMinOn_univ_iff
#print axioms isMaxOn_univ_iff
#print axioms IsMinOn.bddBelow
#print axioms IsMinOn.isGLB
#print axioms IsMaxOn.isLUB
#print axioms IsMaxOn.bddAbove
#print axioms IsMinFilter.tendsto_principal_Ici
#print axioms IsMaxFilter.tendsto_principal_Iic
#print axioms IsMinFilter.isExtr
#print axioms IsMaxFilter.isExtr
#print axioms IsMinOn.isExtr
#print axioms IsMaxOn.isExtr
#print axioms isMinFilter_const
#print axioms isMaxFilter_const
#print axioms isExtrFilter_const
#print axioms isMinOn_const
#print axioms isMaxOn_const
#print axioms isExtrOn_const
#print axioms eventuallyEq_of_isMinFilter_of_isMaxFilter
#print axioms isMinFilter_dual_iff
#print axioms isMaxFilter_dual_iff
#print axioms isExtrFilter_dual_iff
#print axioms isMinOn_dual_iff
#print axioms isMaxOn_dual_iff
#print axioms isExtrOn_dual_iff
#print axioms IsMinFilter.filter_mono
#print axioms IsMaxFilter.filter_mono
#print axioms IsExtrFilter.filter_mono
#print axioms IsMinFilter.filter_inf
#print axioms IsMaxFilter.filter_inf
#print axioms IsExtrFilter.filter_inf
#print axioms IsMinOn.on_subset
#print axioms IsMaxOn.on_subset
#print axioms IsExtrOn.on_subset
#print axioms IsMinOn.inter
#print axioms IsMaxOn.inter
#print axioms IsExtrOn.inter
#print axioms IsMinFilter.comp_mono
#print axioms IsMaxFilter.comp_mono
#print axioms IsExtrFilter.comp_mono
#print axioms IsMinFilter.comp_antitone
#print axioms IsMaxFilter.comp_antitone
#print axioms IsExtrFilter.comp_antitone
#print axioms IsMinOn.comp_mono
#print axioms IsMaxOn.comp_mono
#print axioms IsExtrOn.comp_mono
#print axioms IsMinOn.comp_antitone
#print axioms IsMaxOn.comp_antitone
#print axioms IsExtrOn.comp_antitone
#print axioms IsMinFilter.bicomp_mono
#print axioms IsMaxFilter.bicomp_mono
#print axioms IsMinOn.bicomp_mono
#print axioms IsMaxOn.bicomp_mono
#print axioms IsMinFilter.comp_tendsto
#print axioms IsMaxFilter.comp_tendsto
#print axioms IsExtrFilter.comp_tendsto
#print axioms IsMinOn.on_preimage
#print axioms IsMaxOn.on_preimage
#print axioms IsExtrOn.on_preimage
#print axioms IsMinOn.comp_mapsTo
#print axioms IsMaxOn.comp_mapsTo
#print axioms IsExtrOn.comp_mapsTo
#print axioms IsMinFilter.add
#print axioms IsMaxFilter.add
#print axioms IsMinOn.add
#print axioms IsMaxOn.add
#print axioms IsMinFilter.neg
#print axioms IsMaxFilter.neg
#print axioms IsExtrFilter.neg
#print axioms IsMinOn.neg
#print axioms IsMaxOn.neg
#print axioms IsExtrOn.neg
#print axioms IsMinFilter.sub
#print axioms IsMaxFilter.sub
#print axioms IsMinOn.sub
#print axioms IsMaxOn.sub
#print axioms IsMinFilter.sup
#print axioms IsMaxFilter.sup
#print axioms IsMinOn.sup
#print axioms IsMaxOn.sup
#print axioms IsMinFilter.inf
#print axioms IsMaxFilter.inf
#print axioms IsMinOn.inf
#print axioms IsMaxOn.inf
#print axioms IsMinFilter.min
#print axioms IsMaxFilter.min
#print axioms IsMinOn.min
#print axioms IsMaxOn.min
#print axioms IsMinFilter.max
#print axioms IsMaxFilter.max
#print axioms IsMinOn.max
#print axioms IsMaxOn.max
#print axioms Filter.EventuallyLE.isMaxFilter
#print axioms IsMaxFilter.congr
#print axioms Filter.EventuallyEq.isMaxFilter_iff
#print axioms Filter.EventuallyLE.isMinFilter
#print axioms IsMinFilter.congr
#print axioms Filter.EventuallyEq.isMinFilter_iff
#print axioms IsExtrFilter.congr
#print axioms Filter.EventuallyEq.isExtrFilter_iff
#print axioms IsMaxOn.iSup_eq
#print axioms IsMinOn.iInf_eq
#print axioms sup_eq_of_isMaxOn
#print axioms sup_eq_of_max
#print axioms inf_eq_of_isMinOn
#print axioms inf_eq_of_min

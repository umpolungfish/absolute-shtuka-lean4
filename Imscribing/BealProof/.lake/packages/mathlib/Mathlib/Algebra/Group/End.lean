/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Callum Sutton, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Common

/-!
# Monoids of endomorphisms, groups of automorphisms

This file defines
* the endomorphism monoid structure on `Function.End α := α → α`
* the endomorphism monoid structure on `Monoid.End M := M →* M` and `AddMonoid.End M := M →+ M`
* the automorphism group structure on `Equiv.Perm α := α ≃ α`
* the automorphism group structure on `MulAut M := M ≃* M` and `AddAut M := M ≃+ M`.

## Implementation notes

The definition of multiplication in the endomorphism monoids and automorphism groups agrees with
function composition, and multiplication in `CategoryTheory.End`, but not with
`CategoryTheory.comp`.

## Tags

end monoid, aut group
-/

@[expose] public section

assert_not_exists HeytingAlgebra MonoidWithZero MulAction RelIso

variable {A M G α β γ : Type*}

/-! ### Type endomorphisms -/

variable (α) in
/-- The monoid of endomorphisms.

Note that this is generalized by `CategoryTheory.End` to categories other than `Type u`. -/
protected def Function.End := α → α

instance : Monoid (Function.End α) where
  one := id
  mul := (· ∘ ·)
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  one_mul _ := rfl
  npow n f := f^[n]
  npow_succ _ _ := Function.iterate_succ _ _

instance : Inhabited (Function.End α) := ⟨1⟩

/-! ### Monoid endomorphisms -/

namespace Equiv.Perm

attribute [to_additive_dont_translate] Perm Equiv

instance instOne : One (Perm α) where one := Equiv.refl _
instance instMul : Mul (Perm α) where mul f g := Equiv.trans g f
instance instInv : Inv (Perm α) where inv := Equiv.symm
instance instPowNat : Pow (Perm α) ℕ where
  pow f n := ⟨f^[n], f.symm^[n], f.left_inv.iterate _, f.right_inv.iterate _⟩

instance permGroup : Group (Perm α) where
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := self_trans_symm
  npow n f := f ^ n
  npow_succ _ _ := coe_fn_injective <| Function.iterate_succ _ _
  zpow := zpowRec fun n f ↦ f ^ n
  zpow_succ' _ _ := coe_fn_injective <| Function.iterate_succ _ _

@[simp]
theorem default_eq : (default : Perm α) = 1 :=
#print axioms default_eq
  rfl

/-- The permutation of a type is equivalent to the units group of the endomorphisms monoid of this
type. -/
@[simps]
def equivUnitsEnd : Perm α ≃* Units (Function.End α) where
  toFun e := ⟨⇑e, ⇑e.symm, e.self_comp_symm, e.symm_comp_self⟩
  invFun u :=
    ⟨(u : Function.End α), (↑u⁻¹ : Function.End α), congr_fun u.inv_val, congr_fun u.val_inv⟩
  map_mul' _ _ := rfl

/-- Lift a monoid homomorphism `f : G →* Function.End α` to a monoid homomorphism
`f : G →* Equiv.Perm α`. -/
@[simps!]
def _root_.MonoidHom.toHomPerm {G : Type*} [Group G] (f : G →* Function.End α) : G →* Perm α :=
  equivUnitsEnd.symm.toMonoidHom.comp f.toHomUnits

theorem mul_apply (f g : Perm α) (x) : (f * g) x = f (g x) :=
#print axioms mul_apply
  rfl

theorem one_apply (x) : (1 : Perm α) x = x :=
#print axioms one_apply
  rfl

@[deprecated symm_apply_apply (since := "2025-08-16")]
theorem inv_apply_self (f : Perm α) (x) : f⁻¹ (f x) = x :=
#print axioms inv_apply_self
  f.symm_apply_apply x

@[deprecated apply_symm_apply (since := "2025-08-16")]
theorem apply_inv_self (f : Perm α) (x) : f (f⁻¹ x) = x :=
#print axioms apply_inv_self
  f.apply_symm_apply x

theorem one_def : (1 : Perm α) = Equiv.refl α :=
#print axioms one_def
  rfl

theorem mul_def (f g : Perm α) : f * g = g.trans f :=
#print axioms mul_def
  rfl

theorem inv_def (f : Perm α) : f⁻¹ = f.symm :=
#print axioms inv_def
  rfl

@[simp] lemma coe_inv (f : Perm α) : ⇑f⁻¹ = ⇑f.symm := rfl

@[simp, norm_cast] lemma coe_one : ⇑(1 : Perm α) = id := rfl

@[simp, norm_cast] lemma coe_mul (f g : Perm α) : ⇑(f * g) = f ∘ g := rfl

@[norm_cast] lemma coe_pow (f : Perm α) (n : ℕ) : ⇑(f ^ n) = f^[n] := rfl

@[simp] lemma iterate_eq_pow (f : Perm α) (n : ℕ) : f^[n] = ⇑(f ^ n) := rfl

theorem eq_inv_iff_eq {f : Perm α} {x y : α} : x = f⁻¹ y ↔ f x = y :=
#print axioms eq_inv_iff_eq
  f.eq_symm_apply

theorem inv_eq_iff_eq {f : Perm α} {x y : α} : f⁻¹ x = y ↔ x = f y :=
#print axioms inv_eq_iff_eq
  f.symm_apply_eq

theorem zpow_apply_comm {α : Type*} (σ : Perm α) (m n : ℤ) {x : α} :
#print axioms zpow_apply_comm
    (σ ^ m) ((σ ^ n) x) = (σ ^ n) ((σ ^ m) x) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, zpow_mul_comm]

/-! Lemmas about mixing `Perm` with `Equiv`. Because we have multiple ways to express
`Equiv.refl`, `Equiv.symm`, and `Equiv.trans`, we want simp lemmas for every combination.
The assumption made here is that if you're using the group structure, you want to preserve it after
simp. -/


@[simp]
theorem trans_one {α : Sort*} {β : Type*} (e : α ≃ β) : e.trans (1 : Perm β) = e :=
#print axioms trans_one
  Equiv.trans_refl e

@[simp]
theorem mul_refl (e : Perm α) : e * Equiv.refl α = e :=
#print axioms mul_refl
  Equiv.trans_refl e

@[simp]
theorem one_symm : (1 : Perm α).symm = 1 :=
#print axioms one_symm
  rfl

@[simp]
theorem refl_inv : (Equiv.refl α : Perm α)⁻¹ = 1 :=
#print axioms refl_inv
  rfl

@[simp]
theorem one_trans {α : Type*} {β : Sort*} (e : α ≃ β) : (1 : Perm α).trans e = e :=
#print axioms one_trans
  rfl

@[simp]
theorem refl_mul (e : Perm α) : Equiv.refl α * e = e :=
#print axioms refl_mul
  rfl

@[simp]
theorem inv_trans_self (e : Perm α) : e⁻¹.trans e = 1 :=
#print axioms inv_trans_self
  Equiv.symm_trans_self e

@[simp]
theorem mul_symm (e : Perm α) : e * e.symm = 1 :=
#print axioms mul_symm
  Equiv.symm_trans_self e

@[simp]
theorem self_trans_inv (e : Perm α) : e.trans e⁻¹ = 1 :=
#print axioms self_trans_inv
  Equiv.self_trans_symm e

@[simp]
theorem symm_mul (e : Perm α) : e.symm * e = 1 :=
#print axioms symm_mul
  Equiv.self_trans_symm e

/-! Lemmas about `Equiv.Perm.sumCongr` re-expressed via the group structure. -/


@[simp]
theorem sumCongr_mul {α β : Type*} (e : Perm α) (f : Perm β) (g : Perm α) (h : Perm β) :
#print axioms sumCongr_mul
    sumCongr e f * sumCongr g h = sumCongr (e * g) (f * h) :=
  sumCongr_trans g h e f

@[simp]
theorem sumCongr_inv {α β : Type*} (e : Perm α) (f : Perm β) :
#print axioms sumCongr_inv
    (sumCongr e f)⁻¹ = sumCongr e⁻¹ f⁻¹ :=
  rfl

@[simp]
theorem sumCongr_one {α β : Type*} : sumCongr (1 : Perm α) (1 : Perm β) = 1 :=
#print axioms sumCongr_one
  sumCongr_refl

/-- `Equiv.Perm.sumCongr` as a `MonoidHom`, with its two arguments bundled into a single `Prod`.

This is particularly useful for its `MonoidHom.range` projection, which is the subgroup of
permutations which do not exchange elements between `α` and `β`. -/
@[simps]
def sumCongrHom (α β : Type*) : Perm α × Perm β →* Perm (α ⊕ β) where
  toFun a := sumCongr a.1 a.2
  map_one' := sumCongr_one
  map_mul' _ _ := (sumCongr_mul _ _ _ _).symm

theorem sumCongrHom_injective {α β : Type*} : Function.Injective (sumCongrHom α β) := by
#print axioms sumCongrHom_injective
  rintro ⟨⟩ ⟨⟩ h
  rw [Prod.mk_inj]
  constructor <;> ext i
  · simpa using Equiv.congr_fun h (Sum.inl i)
  · simpa using Equiv.congr_fun h (Sum.inr i)

@[simp]
theorem sumCongr_swap_one {α β : Type*} [DecidableEq α] [DecidableEq β] (i j : α) :
#print axioms sumCongr_swap_one
    sumCongr (Equiv.swap i j) (1 : Perm β) = Equiv.swap (Sum.inl i) (Sum.inl j) :=
  sumCongr_swap_refl i j

@[simp]
theorem sumCongr_one_swap {α β : Type*} [DecidableEq α] [DecidableEq β] (i j : β) :
#print axioms sumCongr_one_swap
    sumCongr (1 : Perm α) (Equiv.swap i j) = Equiv.swap (Sum.inr i) (Sum.inr j) :=
  sumCongr_refl_swap i j

/-! Lemmas about `Equiv.Perm.sigmaCongrRight` re-expressed via the group structure. -/


@[simp]
theorem sigmaCongrRight_mul {α : Type*} {β : α → Type*} (F : ∀ a, Perm (β a))
#print axioms sigmaCongrRight_mul
    (G : ∀ a, Perm (β a)) : sigmaCongrRight F * sigmaCongrRight G = sigmaCongrRight (F * G) :=
  rfl

@[simp]
theorem sigmaCongrRight_inv {α : Type*} {β : α → Type*} (F : ∀ a, Perm (β a)) :
#print axioms sigmaCongrRight_inv
    (sigmaCongrRight F)⁻¹ = sigmaCongrRight fun a => (F a)⁻¹ :=
  rfl

@[simp]
theorem sigmaCongrRight_one {α : Type*} {β : α → Type*} :
#print axioms sigmaCongrRight_one
    sigmaCongrRight (1 : ∀ a, Equiv.Perm <| β a) = 1 :=
  rfl

/-- `Equiv.Perm.sigmaCongrRight` as a `MonoidHom`.

This is particularly useful for its `MonoidHom.range` projection, which is the subgroup of
permutations which do not exchange elements between fibers. -/
@[simps]
def sigmaCongrRightHom {α : Type*} (β : α → Type*) : (∀ a, Perm (β a)) →* Perm (Σ a, β a) where
  toFun := sigmaCongrRight
  map_one' := sigmaCongrRight_one
  map_mul' _ _ := (sigmaCongrRight_mul _ _).symm

theorem sigmaCongrRightHom_injective {α : Type*} {β : α → Type*} :
#print axioms sigmaCongrRightHom_injective
    Function.Injective (sigmaCongrRightHom β) := by
  intro x y h
  ext a b
  simpa using Equiv.congr_fun h ⟨a, b⟩

/-- `Equiv.Perm.subtypeCongr` as a `MonoidHom`. -/
@[simps]
def subtypeCongrHom (p : α → Prop) [DecidablePred p] :
    Perm { a // p a } × Perm { a // ¬p a } →* Perm α where
  toFun pair := Perm.subtypeCongr pair.fst pair.snd
  map_one' := Perm.subtypeCongr.refl
  map_mul' _ _ := (Perm.subtypeCongr.trans _ _ _ _).symm

theorem subtypeCongrHom_injective (p : α → Prop) [DecidablePred p] :
#print axioms subtypeCongrHom_injective
    Function.Injective (subtypeCongrHom p) := by
  rintro ⟨⟩ ⟨⟩ h
  rw [Prod.mk_inj]
  constructor <;> ext i <;> simpa using Equiv.congr_fun h i

/-- If `e` is also a permutation, we can write `permCongr`
completely in terms of the group structure. -/
@[simp]
theorem _root_.Equiv.permCongr_eq_mul (e p : Perm α) : e.permCongr p = e * p * e⁻¹ :=
#print axioms _root_.Equiv.permCongr_eq_mul
  rfl

@[deprecated (since := "2025-08-29")] alias permCongr_eq_mul := Equiv.permCongr_eq_mul

@[simp]
lemma _root_.Equiv.permCongr_mul (e : α ≃ β) (p q : Perm α) :
#print axioms _root_.Equiv.permCongr_mul
    e.permCongr (p * q) = e.permCongr p * e.permCongr q :=
  permCongr_trans e q p |>.symm

def _root_.Equiv.permCongrHom (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := e.permCongr
  map_mul' p q := e.permCongr_mul p q

attribute [inherit_doc Equiv.permCongr] Equiv.permCongrHom
extend_docs Equiv.permCongrHom after "This is `Equiv.permCongr` as a `MulEquiv`."

@[deprecated (since := "2025-08-23")] alias permCongrHom := Equiv.permCongrHom

@[simp]
theorem _root_.Equiv.permCongrHom_symm (e : α ≃ β) :
#print axioms _root_.Equiv.permCongrHom_symm
    e.permCongrHom.symm = e.symm.permCongrHom :=
  rfl

@[simp]
theorem _root_.Equiv.permCongrHom_trans (e : α ≃ β) (e' : β ≃ γ) :
#print axioms _root_.Equiv.permCongrHom_trans
    e.permCongrHom.trans e'.permCongrHom = (e.trans e').permCongrHom :=
  rfl

@[simp]
lemma _root_.Equiv.permCongrHom_coe_equiv (e : α ≃ β) :
#print axioms _root_.Equiv.permCongrHom_coe_equiv
    (↑e.permCongrHom : Perm α ≃ Perm β) = e.permCongr :=
  rfl

@[simp]
lemma _root_.Equiv.permCongrHom_coe (e : α ≃ β) : ⇑e.permCongrHom = ⇑e.permCongr :=
#print axioms _root_.Equiv.permCongrHom_coe
  rfl

section ExtendDomain

/-! Lemmas about `Equiv.Perm.extendDomain` re-expressed via the group structure. -/


variable (e : Perm α) {p : β → Prop} [DecidablePred p] (f : α ≃ Subtype p)

@[simp]
theorem extendDomain_one : extendDomain 1 f = 1 :=
#print axioms extendDomain_one
  extendDomain_refl f

@[simp]
theorem extendDomain_inv : (e.extendDomain f)⁻¹ = e⁻¹.extendDomain f :=
#print axioms extendDomain_inv
  rfl

@[simp]
theorem extendDomain_mul (e e' : Perm α) :
#print axioms extendDomain_mul
    e.extendDomain f * e'.extendDomain f = (e * e').extendDomain f :=
  extendDomain_trans _ _ _

/-- `extendDomain` as a group homomorphism -/
@[simps]
def extendDomainHom : Perm α →* Perm β where
  toFun e := extendDomain e f
  map_one' := extendDomain_one f
  map_mul' e e' := (extendDomain_mul f e e').symm

theorem extendDomainHom_injective : Function.Injective (extendDomainHom f) :=
#print axioms extendDomainHom_injective
  (injective_iff_map_eq_one (extendDomainHom f)).mpr fun e he =>
    ext fun x => f.injective <|
      Subtype.ext ((extendDomain_apply_image e f x).symm.trans (Perm.ext_iff.mp he (f x)))

@[simp]
theorem extendDomain_eq_one_iff {e : Perm α} {f : α ≃ Subtype p} : e.extendDomain f = 1 ↔ e = 1 :=
#print axioms extendDomain_eq_one_iff
  (injective_iff_map_eq_one' (extendDomainHom f)).mp (extendDomainHom_injective f) e

@[simp]
lemma extendDomain_pow (n : ℕ) : (e ^ n).extendDomain f = e.extendDomain f ^ n :=
#print axioms extendDomain_pow
  map_pow (extendDomainHom f) _ _

@[simp]
lemma extendDomain_zpow (n : ℤ) : (e ^ n).extendDomain f = e.extendDomain f ^ n :=
#print axioms extendDomain_zpow
  map_zpow (extendDomainHom f) _ _

end ExtendDomain

section Subtype

variable {p : α → Prop} {f : Perm α}

/-- If the permutation `f` fixes the subtype `{x // p x}`, then this returns the permutation
  on `{x // p x}` induced by `f`. -/
def subtypePerm (f : Perm α) (h : ∀ x, p (f x) ↔ p x) : Perm { x // p x } where
  toFun := fun x => ⟨f x, (h _).2 x.2⟩
  invFun := fun x => ⟨f⁻¹ x, (h (f⁻¹ x)).1 <| by simpa using x.2⟩
  left_inv _ := by simp
  right_inv _ := by simp

@[simp]
theorem subtypePerm_apply (f : Perm α) (h : ∀ x, p (f x) ↔ p x) (x : { x // p x }) :
#print axioms subtypePerm_apply
    subtypePerm f h x = ⟨f x, (h _).2 x.2⟩ :=
  rfl

@[simp]
theorem subtypePerm_one (p : α → Prop) (h := fun _ => Iff.rfl) : @subtypePerm α p 1 h = 1 :=
#print axioms subtypePerm_one
  rfl

@[simp]
theorem subtypePerm_mul (f g : Perm α) (hf hg) :
#print axioms subtypePerm_mul
    (f.subtypePerm hf * g.subtypePerm hg : Perm { x // p x }) =
      (f * g).subtypePerm fun _ => (hf _).trans <| hg _ :=
  rfl

set_option backward.privateInPublic true in
private theorem inv_aux : (∀ x, p (f x) ↔ p x) ↔ ∀ x, p (f⁻¹ x) ↔ p x :=
#print axioms inv_aux
  f⁻¹.surjective.forall.trans <| by simp [Iff.comm]

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- See `Equiv.Perm.inv_subtypePerm`. -/
theorem subtypePerm_inv (f : Perm α) (hf) :
#print axioms subtypePerm_inv
    f⁻¹.subtypePerm hf = (f.subtypePerm <| inv_aux.2 hf : Perm { x // p x })⁻¹ :=
  rfl

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- See `Equiv.Perm.subtypePerm_inv`. -/
@[simp]
theorem inv_subtypePerm (f : Perm α) (hf) :
#print axioms inv_subtypePerm
    (f.subtypePerm hf : Perm { x // p x })⁻¹ = f⁻¹.subtypePerm (inv_aux.1 hf) :=
  rfl

set_option backward.privateInPublic true in
private theorem pow_aux (hf : ∀ x, p (f x) ↔ p x) : ∀ {n : ℕ} (x), p ((f ^ n) x) ↔ p x
#print axioms pow_aux
  | 0, _ => Iff.rfl
  | _ + 1, _ => (pow_aux hf (f _)).trans (hf _)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[simp]
theorem subtypePerm_pow (f : Perm α) (n : ℕ) (hf) :
#print axioms subtypePerm_pow
    (f.subtypePerm hf : Perm { x // p x }) ^ n = (f ^ n).subtypePerm (pow_aux hf) := by
  induction n with
  | zero => simp
  | succ n ih => simp_rw [pow_succ', ih, subtypePerm_mul]

set_option backward.privateInPublic true in
private theorem zpow_aux (hf : ∀ x, p (f x) ↔ p x) : ∀ {n : ℤ} (x), p ((f ^ n) x) ↔ p x
#print axioms zpow_aux
  | Int.ofNat _ => pow_aux hf
  | Int.negSucc n => by
    rw [zpow_negSucc]
    exact pow_aux (inv_aux.1 hf)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[simp]
theorem subtypePerm_zpow (f : Perm α) (n : ℤ) (hf) :
#print axioms subtypePerm_zpow
    (f.subtypePerm hf ^ n : Perm { x // p x }) = (f ^ n).subtypePerm (zpow_aux hf) := by
  cases n with
  | ofNat n => exact subtypePerm_pow _ _ _
  | negSucc n => simp only [zpow_negSucc, subtypePerm_pow, subtypePerm_inv]

variable [DecidablePred p] {a : α}

/-- The inclusion map of permutations on a subtype of `α` into permutations of `α`,
  fixing the other points. -/
def ofSubtype : Perm (Subtype p) →* Perm α where
  toFun f := extendDomain f (Equiv.refl (Subtype p))
  map_one' := Equiv.Perm.extendDomain_one _
  map_mul' f g := (Equiv.Perm.extendDomain_mul _ f g).symm

theorem ofSubtype_subtypePerm {f : Perm α} (h₁ : ∀ x, p (f x) ↔ p x) (h₂ : ∀ x, f x ≠ x → p x) :
#print axioms ofSubtype_subtypePerm
    ofSubtype (subtypePerm f h₁) = f :=
  Equiv.ext fun x => by
    by_cases hx : p x
    · exact (subtypePerm f h₁).extendDomain_apply_subtype _ hx
    · rw [ofSubtype, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]
      exact not_not.mp fun h => hx (h₂ x (Ne.symm h))

theorem ofSubtype_apply_of_mem (f : Perm (Subtype p)) (ha : p a) : ofSubtype f a = f ⟨a, ha⟩ :=
#print axioms ofSubtype_apply_of_mem
  extendDomain_apply_subtype _ _ ha

@[simp]
theorem ofSubtype_apply_coe (f : Perm (Subtype p)) (x : Subtype p) : ofSubtype f x = f x :=
#print axioms ofSubtype_apply_coe
  Subtype.casesOn x fun _ => ofSubtype_apply_of_mem f

theorem ofSubtype_apply_of_not_mem (f : Perm (Subtype p)) (ha : ¬p a) : ofSubtype f a = a :=
#print axioms ofSubtype_apply_of_not_mem
  extendDomain_apply_not_subtype _ _ ha

theorem ofSubtype_apply_mem_iff_mem (f : Perm (Subtype p)) (x : α) :
#print axioms ofSubtype_apply_mem_iff_mem
    p ((ofSubtype f : α → α) x) ↔ p x :=
  if h : p x then by
    simpa only [h, iff_true, MonoidHom.coe_mk, ofSubtype_apply_of_mem f h] using (f ⟨x, h⟩).2
  else by simp [h, ofSubtype_apply_of_not_mem f h]

theorem ofSubtype_injective : Function.Injective (ofSubtype : Perm (Subtype p) → Perm α) := by
#print axioms ofSubtype_injective
  intro x y h
  rw [Perm.ext_iff] at h ⊢
  intro a
  specialize h a
  rwa [ofSubtype_apply_coe, ofSubtype_apply_coe, SetCoe.ext_iff] at h

@[simp]
theorem subtypePerm_ofSubtype (f : Perm (Subtype p)) :
#print axioms subtypePerm_ofSubtype
    subtypePerm (ofSubtype f) (ofSubtype_apply_mem_iff_mem f) = f :=
  Equiv.ext fun x => Subtype.coe_injective (ofSubtype_apply_coe f x)

theorem ofSubtype_subtypePerm_of_mem {p : α → Prop} [DecidablePred p]
#print axioms ofSubtype_subtypePerm_of_mem
    {g : Perm α} (hg : ∀ (x : α), p (g x) ↔ p x)
    {a : α} (ha : p a) : (ofSubtype (g.subtypePerm hg)) a = g a :=
  ofSubtype_apply_of_mem (g.subtypePerm hg) ha

theorem ofSubtype_subtypePerm_of_not_mem {p : α → Prop} [DecidablePred p]
#print axioms ofSubtype_subtypePerm_of_not_mem
    {g : Perm α} (hg : ∀ (x : α), p (g x) ↔ p x)
    {a : α} (ha : ¬ p a) : (ofSubtype (g.subtypePerm hg)) a = a :=
  ofSubtype_apply_of_not_mem (g.subtypePerm hg) ha

/-- Permutations on a subtype are equivalent to permutations on the original type that fix pointwise
the rest. -/
@[simps]
protected def subtypeEquivSubtypePerm (p : α → Prop) [DecidablePred p] :
    Perm (Subtype p) ≃ { f : Perm α // ∀ a, ¬p a → f a = a } where
  toFun f := ⟨ofSubtype f, fun _ => f.ofSubtype_apply_of_not_mem⟩
  invFun f :=
    (f : Perm α).subtypePerm fun _ =>
      ⟨Decidable.not_imp_not.1 fun hfa => (f.prop _ hfa).symm ▸ hfa,
        Decidable.not_imp_not.1 fun hfa ha => hfa <| f.val.injective (f.prop _ hfa).symm ▸ ha⟩
  left_inv := Equiv.Perm.subtypePerm_ofSubtype
  right_inv f :=
    Subtype.ext ((Equiv.Perm.ofSubtype_subtypePerm _) fun a => Not.decidable_imp_symm <| f.prop a)

theorem subtypeEquivSubtypePerm_apply_of_mem (f : Perm (Subtype p)) (h : p a) :
#print axioms subtypeEquivSubtypePerm_apply_of_mem
    (Perm.subtypeEquivSubtypePerm p f).1 a = f ⟨a, h⟩ :=
  f.ofSubtype_apply_of_mem h

theorem subtypeEquivSubtypePerm_apply_of_not_mem (f : Perm (Subtype p)) (h : ¬p a) :
#print axioms subtypeEquivSubtypePerm_apply_of_not_mem
    ((Perm.subtypeEquivSubtypePerm p) f).1 a = a :=
  f.ofSubtype_apply_of_not_mem h

end Subtype

end Perm

section Swap

variable [DecidableEq α]

@[simp]
theorem swap_inv (x y : α) : (swap x y)⁻¹ = swap x y :=
#print axioms swap_inv
  rfl

@[simp]
theorem swap_mul_self (i j : α) : swap i j * swap i j = 1 :=
#print axioms swap_mul_self
  swap_swap i j

theorem swap_mul_eq_mul_swap (f : Perm α) (x y : α) : swap x y * f = f * swap (f⁻¹ x) (f⁻¹ y) :=
#print axioms swap_mul_eq_mul_swap
  Equiv.ext fun z => by
    simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> simp_all [eq_symm_apply]

theorem mul_swap_eq_swap_mul (f : Perm α) (x y : α) : f * swap x y = swap (f x) (f y) * f := by
#print axioms mul_swap_eq_swap_mul
  simp [swap_mul_eq_mul_swap]

theorem swap_apply_apply (f : Perm α) (x y : α) : swap (f x) (f y) = f * swap x y * f⁻¹ := by
#print axioms swap_apply_apply
  rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]

/-- Left-multiplying a permutation with `swap i j` twice gives the original permutation.

  This specialization of `swap_mul_self` is useful when using cosets of permutations.
-/
@[simp]
theorem swap_mul_self_mul (i j : α) (σ : Perm α) : Equiv.swap i j * (Equiv.swap i j * σ) = σ := by
#print axioms swap_mul_self_mul
  simp [← mul_assoc]

/-- Right-multiplying a permutation with `swap i j` twice gives the original permutation.

  This specialization of `swap_mul_self` is useful when using cosets of permutations.
-/
@[simp]
theorem mul_swap_mul_self (i j : α) (σ : Perm α) : σ * Equiv.swap i j * Equiv.swap i j = σ := by
#print axioms mul_swap_mul_self
  rw [mul_assoc, swap_mul_self, mul_one]

/-- A stronger version of `mul_right_injective` -/
@[simp]
theorem swap_mul_involutive (i j : α) : Function.Involutive (Equiv.swap i j * ·) :=
#print axioms swap_mul_involutive
  swap_mul_self_mul i j

/-- A stronger version of `mul_left_injective` -/
@[simp]
theorem mul_swap_involutive (i j : α) : Function.Involutive (· * Equiv.swap i j) :=
#print axioms mul_swap_involutive
  mul_swap_mul_self i j

@[simp]
theorem swap_eq_one_iff {i j : α} : swap i j = (1 : Perm α) ↔ i = j :=
#print axioms swap_eq_one_iff
  swap_eq_refl_iff

theorem swap_mul_eq_iff {i j : α} {σ : Perm α} : swap i j * σ = σ ↔ i = j := by
#print axioms swap_mul_eq_iff
  rw [mul_eq_right, swap_eq_one_iff]

theorem mul_swap_eq_iff {i j : α} {σ : Perm α} : σ * swap i j = σ ↔ i = j := by
#print axioms mul_swap_eq_iff
  rw [mul_eq_left, swap_eq_one_iff]

theorem swap_mul_swap_mul_swap {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) :
#print axioms swap_mul_swap_mul_swap
    swap y z * swap x y * swap y z = swap z x := by
  nth_rewrite 3 [← swap_inv]
  rw [← swap_apply_apply, swap_apply_left, swap_apply_of_ne_of_ne hxy hxz, swap_comm]

end Swap

section Group
variable [Group α] (a b : α)

@[to_additive (attr := simp)]
lemma mulLeft_one : Equiv.mulLeft (1 : α) = 1 := ext one_mul
#print axioms mulLeft_one

@[to_additive (attr := simp)]
lemma mulRight_one : Equiv.mulRight (1 : α) = 1 := ext mul_one
#print axioms mulRight_one

@[to_additive (attr := simp)]
lemma mulLeft_mul : Equiv.mulLeft (a * b) = Equiv.mulLeft a * Equiv.mulLeft b :=
#print axioms mulLeft_mul
  ext <| mul_assoc _ _

@[to_additive (attr := simp)]
lemma mulRight_mul : Equiv.mulRight (a * b) = Equiv.mulRight b * Equiv.mulRight a :=
#print axioms mulRight_mul
  ext fun _ ↦ (mul_assoc _ _ _).symm

@[to_additive (attr := simp)]
lemma inv_mulLeft : (Equiv.mulLeft a)⁻¹ = Equiv.mulLeft a⁻¹ := Equiv.coe_inj.1 rfl
#print axioms inv_mulLeft

@[to_additive (attr := simp)]
lemma inv_mulRight : (Equiv.mulRight a)⁻¹ = Equiv.mulRight a⁻¹ := Equiv.coe_inj.1 rfl
#print axioms inv_mulRight

@[to_additive (attr := simp)]
lemma pow_mulLeft (n : ℕ) : Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n) := by
#print axioms pow_mulLeft
  ext; simp [Perm.coe_pow]

@[to_additive (attr := simp)]
lemma pow_mulRight (n : ℕ) : Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n) := by
#print axioms pow_mulRight
  ext; simp [Perm.coe_pow]

@[to_additive (attr := simp)]
lemma zpow_mulLeft : ∀ n : ℤ, Equiv.mulLeft a ^ n = Equiv.mulLeft (a ^ n)
#print axioms zpow_mulLeft
  | Int.ofNat n => by simp
  | Int.negSucc n => by simp

@[to_additive (attr := simp)]
lemma zpow_mulRight : ∀ n : ℤ, Equiv.mulRight a ^ n = Equiv.mulRight (a ^ n)
#print axioms zpow_mulRight
  | Int.ofNat n => by simp
  | Int.negSucc n => by simp

end Group
end Equiv

/-- The group of multiplicative automorphisms. -/
@[to_additive /-- The group of additive automorphisms. -/]
abbrev MulAut (M : Type*) [Mul M] :=
  M ≃* M

namespace MulAut

variable (M) [Mul M]

/-- The group operation on multiplicative automorphisms is defined by `g h => MulEquiv.trans h g`.
This means that multiplication agrees with composition, `(g*h)(x) = g (h x)`.
-/
instance : Group (MulAut M) where
  mul g h := MulEquiv.trans h g
  one := MulEquiv.refl _
  inv := MulEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := MulEquiv.self_trans_symm

instance : Inhabited (MulAut M) :=
  ⟨1⟩

@[simp]
theorem coe_mul (e₁ e₂ : MulAut M) : ⇑(e₁ * e₂) = e₁ ∘ e₂ :=
#print axioms coe_mul
  rfl

@[simp]
theorem coe_one : ⇑(1 : MulAut M) = id :=
#print axioms coe_one
  rfl

@[simp]
theorem coe_inv (e : MulAut M) : ⇑e⁻¹ = e.symm := rfl
#print axioms coe_inv

theorem mul_def (e₁ e₂ : MulAut M) : e₁ * e₂ = e₂.trans e₁ :=
#print axioms mul_def
  rfl

theorem one_def : (1 : MulAut M) = MulEquiv.refl _ :=
#print axioms one_def
  rfl

theorem inv_def (e₁ : MulAut M) : e₁⁻¹ = e₁.symm :=
#print axioms inv_def
  rfl

@[simp]
theorem inv_symm (e : MulAut M) : e⁻¹.symm = e := rfl
#print axioms inv_symm

@[simp]
theorem symm_inv (e : MulAut M) : (e.symm)⁻¹ = e := rfl
#print axioms symm_inv

@[simp]
theorem inv_apply (e : MulAut M) (m : M) : e⁻¹ m = e.symm m := by
#print axioms inv_apply
  rw [inv_def]

@[simp]
theorem mul_apply (e₁ e₂ : MulAut M) (m : M) : (e₁ * e₂) m = e₁ (e₂ m) :=
#print axioms mul_apply
  rfl

@[simp]
theorem one_apply (m : M) : (1 : MulAut M) m = m :=
#print axioms one_apply
  rfl

theorem apply_inv_self (e : MulAut M) (m : M) : e (e⁻¹ m) = m :=
#print axioms apply_inv_self
  MulEquiv.apply_symm_apply _ _

theorem inv_apply_self (e : MulAut M) (m : M) : e⁻¹ (e m) = m :=
#print axioms inv_apply_self
  MulEquiv.apply_symm_apply _ _

/-- Monoid hom from the group of multiplicative automorphisms to the group of permutations. -/
def toPerm : MulAut M →* Equiv.Perm M where
  toFun := MulEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Group conjugation, `MulAut.conj g h = g * h * g⁻¹`, as a monoid homomorphism
mapping multiplication in `G` into multiplication in the automorphism group `MulAut G`.
See also the type `ConjAct G` for any group `G`, which has a `MulAction (ConjAct G) G` instance
where `conj G` acts on `G` by conjugation. -/
def conj [Group G] : G →* MulAut G where
  toFun g :=
    { toFun := fun h => g * h * g⁻¹
      invFun := fun h => g⁻¹ * h * g
      left_inv := fun _ => by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      right_inv := fun _ => by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      map_mul' := by simp only [mul_assoc, inv_mul_cancel_left, forall_const] }
  map_mul' g₁ g₂ := by
    ext h
    change g₁ * g₂ * h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * h * g₂⁻¹) * g₁⁻¹
    simp only [mul_assoc, mul_inv_rev]
  map_one' := by ext; simp only [one_mul, inv_one, mul_one, one_apply]; rfl

@[simp]
theorem conj_apply [Group G] (g h : G) : conj g h = g * h * g⁻¹ :=
#print axioms conj_apply
  rfl

@[simp]
theorem conj_symm_apply [Group G] (g h : G) : (conj g).symm h = g⁻¹ * h * g :=
#print axioms conj_symm_apply
  rfl

theorem conj_inv_apply [Group G] (g h : G) : (conj g)⁻¹ h = g⁻¹ * h * g :=
#print axioms conj_inv_apply
  rfl

/-- Isomorphic groups have isomorphic automorphism groups. -/
@[simps]
def congr [Group G] {H : Type*} [Group H] (ϕ : G ≃* H) :
    MulAut G ≃* MulAut H where
  toFun f := ϕ.symm.trans (f.trans ϕ)
  invFun f := ϕ.trans (f.trans ϕ.symm)
  left_inv _ := by simp [DFunLike.ext_iff]
  right_inv _ := by simp [DFunLike.ext_iff]
  map_mul' := by simp [DFunLike.ext_iff]

end MulAut

namespace AddAut

variable (A) [Add A]

/-- The group operation on additive automorphisms is defined by `g h => AddEquiv.trans h g`.
This means that multiplication agrees with composition, `(g*h)(x) = g (h x)`.
-/
instance : Group (AddAut A) where
  mul g h := AddEquiv.trans h g
  one := AddEquiv.refl _
  inv := AddEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := AddEquiv.self_trans_symm

instance : Inhabited (AddAut A) :=
  ⟨1⟩

@[simp]
theorem coe_mul (e₁ e₂ : AddAut A) : ⇑(e₁ * e₂) = e₁ ∘ e₂ :=
#print axioms coe_mul
  rfl

@[simp]
theorem coe_one : ⇑(1 : AddAut A) = id :=
#print axioms coe_one
  rfl

@[simp]
theorem coe_inv (e : AddAut A) : ⇑e⁻¹ = e.symm := rfl
#print axioms coe_inv

theorem mul_def (e₁ e₂ : AddAut A) : e₁ * e₂ = e₂.trans e₁ :=
#print axioms mul_def
  rfl

theorem one_def : (1 : AddAut A) = AddEquiv.refl _ :=
#print axioms one_def
  rfl

theorem inv_def (e₁ : AddAut A) : e₁⁻¹ = e₁.symm :=
#print axioms inv_def
  rfl

@[simp]
theorem mul_apply (e₁ e₂ : AddAut A) (a : A) : (e₁ * e₂) a = e₁ (e₂ a) :=
#print axioms mul_apply
  rfl

@[simp]
theorem one_apply (a : A) : (1 : AddAut A) a = a :=
#print axioms one_apply
  rfl

@[simp]
theorem inv_symm (e : AddAut A) : e⁻¹.symm = e := rfl
#print axioms inv_symm

@[simp]
theorem symm_inv (e : AddAut A) : e.symm⁻¹ = e := rfl
#print axioms symm_inv

@[simp]
theorem inv_apply (e : AddAut A) (a : A) : e⁻¹ a = e.symm a := rfl
#print axioms inv_apply

theorem inv_apply_self (e : AddAut A) (a : A) : e⁻¹ (e a) = a :=
#print axioms inv_apply_self
  AddEquiv.apply_symm_apply _ _

theorem apply_inv_self (e : AddAut A) (a : A) : e (e⁻¹ a) = a :=
#print axioms apply_inv_self
  AddEquiv.apply_symm_apply _ _

/-- Monoid hom from the group of multiplicative automorphisms to the group of permutations. -/
def toPerm : AddAut A →* Equiv.Perm A where
  toFun := AddEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Additive group conjugation, `AddAut.conj g h = g + h - g`, as an additive monoid
homomorphism mapping addition in `G` into multiplication in the automorphism group `AddAut G`
(written additively in order to define the map). -/
def conj [AddGroup G] : G →+ Additive (AddAut G) where
  toFun g :=
    @Additive.ofMul (AddAut G)
      { toFun := fun h => g + h + -g
        -- this definition is chosen to match `MulAut.conj`
        invFun := fun h => -g + h + g
        left_inv := fun _ => by
          simp only [add_assoc, neg_add_cancel_left, neg_add_cancel, add_zero]
        right_inv := fun _ => by
          simp only [add_assoc, add_neg_cancel_left, add_neg_cancel, add_zero]
        map_add' := by simp only [add_assoc, neg_add_cancel_left, forall_const] }
  map_add' g₁ g₂ := by
    apply Additive.toMul.injective; ext h
    change g₁ + g₂ + h + -(g₁ + g₂) = g₁ + (g₂ + h + -g₂) + -g₁
    simp only [add_assoc, neg_add_rev]
  map_zero' := by
    apply Additive.toMul.injective; ext
    simp only [zero_add, neg_zero, add_zero, toMul_ofMul, toMul_zero, one_apply]
    rfl

@[simp]
theorem conj_apply [AddGroup G] (g h : G) : (conj g).toMul h = g + h + -g :=
#print axioms conj_apply
  rfl

@[simp]
theorem conj_symm_apply [AddGroup G] (g h : G) : (conj g).toMul.symm h = -g + h + g :=
#print axioms conj_symm_apply
  rfl

theorem conj_inv_apply [AddGroup G] (g h : G) : (conj g).toMul⁻¹ h = -g + h + g :=
#print axioms conj_inv_apply
  rfl

theorem neg_conj_apply [AddGroup G] (g h : G) : (-conj g).toMul h = -g + h + g := by
#print axioms neg_conj_apply
  simp

/-- Isomorphic additive groups have isomorphic automorphism groups. -/
@[simps]
def congr [AddGroup G] {H : Type*} [AddGroup H] (ϕ : G ≃+ H) :
    AddAut G ≃* AddAut H where
  toFun f := ϕ.symm.trans (f.trans ϕ)
  invFun f := ϕ.trans (f.trans ϕ.symm)
  left_inv _ := by simp [DFunLike.ext_iff]
  right_inv _ := by simp [DFunLike.ext_iff]
  map_mul' := by simp [DFunLike.ext_iff]

end AddAut

variable (G)

/-- `Multiplicative G` and `G` have isomorphic automorphism groups. -/
@[simps!]
def MulAutMultiplicative [AddGroup G] : MulAut (Multiplicative G) ≃* AddAut G :=
  { AddEquiv.toMultiplicative.symm with map_mul' := fun _ _ ↦ rfl }

/-- `Additive G` and `G` have isomorphic automorphism groups. -/
@[simps!]
def AddAutAdditive [Group G] : AddAut (Additive G) ≃* MulAut G :=
  { MulEquiv.toAdditive.symm with map_mul' := fun _ _ ↦ rfl }

#print axioms Function.End
#print axioms instOne
#print axioms instMul
#print axioms instInv
#print axioms instPowNat
#print axioms permGroup
#print axioms default_eq
#print axioms equivUnitsEnd
#print axioms _root_.MonoidHom.toHomPerm
#print axioms mul_apply
#print axioms one_apply
#print axioms inv_apply_self
#print axioms apply_inv_self
#print axioms one_def
#print axioms mul_def
#print axioms inv_def
#print axioms eq_inv_iff_eq
#print axioms inv_eq_iff_eq
#print axioms zpow_apply_comm
#print axioms trans_one
#print axioms mul_refl
#print axioms one_symm
#print axioms refl_inv
#print axioms one_trans
#print axioms refl_mul
#print axioms inv_trans_self
#print axioms mul_symm
#print axioms self_trans_inv
#print axioms symm_mul
#print axioms sumCongr_mul
#print axioms sumCongr_inv
#print axioms sumCongr_one
#print axioms sumCongrHom
#print axioms sumCongrHom_injective
#print axioms sumCongr_swap_one
#print axioms sumCongr_one_swap
#print axioms sigmaCongrRight_mul
#print axioms sigmaCongrRight_inv
#print axioms sigmaCongrRight_one
#print axioms sigmaCongrRightHom
#print axioms sigmaCongrRightHom_injective
#print axioms subtypeCongrHom
#print axioms subtypeCongrHom_injective
#print axioms _root_.Equiv.permCongr_eq_mul
#print axioms _root_.Equiv.permCongr_mul
#print axioms _root_.Equiv.permCongrHom
#print axioms _root_.Equiv.permCongrHom_symm
#print axioms _root_.Equiv.permCongrHom_trans
#print axioms _root_.Equiv.permCongrHom_coe_equiv
#print axioms _root_.Equiv.permCongrHom_coe
#print axioms extendDomain_one
#print axioms extendDomain_inv
#print axioms extendDomain_mul
#print axioms extendDomainHom
#print axioms extendDomainHom_injective
#print axioms extendDomain_eq_one_iff
#print axioms extendDomain_pow
#print axioms extendDomain_zpow
#print axioms subtypePerm
#print axioms subtypePerm_apply
#print axioms subtypePerm_one
#print axioms subtypePerm_mul
#print axioms inv_aux
#print axioms subtypePerm_inv
#print axioms inv_subtypePerm
#print axioms pow_aux
#print axioms subtypePerm_pow
#print axioms zpow_aux
#print axioms subtypePerm_zpow
#print axioms ofSubtype
#print axioms ofSubtype_subtypePerm
#print axioms ofSubtype_apply_of_mem
#print axioms ofSubtype_apply_coe
#print axioms ofSubtype_apply_of_not_mem
#print axioms ofSubtype_apply_mem_iff_mem
#print axioms ofSubtype_injective
#print axioms subtypePerm_ofSubtype
#print axioms ofSubtype_subtypePerm_of_mem
#print axioms ofSubtype_subtypePerm_of_not_mem
#print axioms subtypeEquivSubtypePerm
#print axioms subtypeEquivSubtypePerm_apply_of_mem
#print axioms subtypeEquivSubtypePerm_apply_of_not_mem
#print axioms swap_inv
#print axioms swap_mul_self
#print axioms swap_mul_eq_mul_swap
#print axioms mul_swap_eq_swap_mul
#print axioms swap_apply_apply
#print axioms swap_mul_self_mul
#print axioms mul_swap_mul_self
#print axioms swap_mul_involutive
#print axioms mul_swap_involutive
#print axioms swap_eq_one_iff
#print axioms swap_mul_eq_iff
#print axioms mul_swap_eq_iff
#print axioms swap_mul_swap_mul_swap
#print axioms mulLeft_one
#print axioms mulRight_one
#print axioms mulLeft_mul
#print axioms mulRight_mul
#print axioms inv_mulLeft
#print axioms inv_mulRight
#print axioms pow_mulLeft
#print axioms pow_mulRight
#print axioms zpow_mulLeft
#print axioms zpow_mulRight
#print axioms coe_mul
#print axioms coe_one
#print axioms coe_inv
#print axioms mul_def
#print axioms one_def
#print axioms inv_def
#print axioms inv_symm
#print axioms symm_inv
#print axioms inv_apply
#print axioms mul_apply
#print axioms one_apply
#print axioms apply_inv_self
#print axioms inv_apply_self
#print axioms toPerm
#print axioms conj
#print axioms conj_apply
#print axioms conj_symm_apply
#print axioms conj_inv_apply
#print axioms congr
#print axioms coe_mul
#print axioms coe_one
#print axioms coe_inv
#print axioms mul_def
#print axioms one_def
#print axioms inv_def
#print axioms mul_apply
#print axioms one_apply
#print axioms inv_symm
#print axioms symm_inv
#print axioms inv_apply
#print axioms inv_apply_self
#print axioms apply_inv_self
#print axioms toPerm
#print axioms conj
#print axioms conj_apply
#print axioms conj_symm_apply
#print axioms conj_inv_apply
#print axioms neg_conj_apply
#print axioms congr
#print axioms MulAutMultiplicative
#print axioms AddAutAdditive

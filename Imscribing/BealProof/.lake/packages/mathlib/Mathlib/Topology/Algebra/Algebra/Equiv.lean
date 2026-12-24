/-
Copyright (c) 2024 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Isomorphisms of topological algebras

This file contains an API for `ContinuousAlgEquiv R A B`, the type of
continuous `R`-algebra isomorphisms with continuous inverses. Here `R` is a
commutative (semi)ring, and `A` and `B` are `R`-algebras with topologies.

## Main definitions

Let `R` be a commutative semiring and let `A` and `B` be `R`-algebras which
are also topological spaces.

* `ContinuousAlgEquiv R A B`: the type of continuous `R`-algebra isomorphisms
  from `A` to `B` with continuous inverses.

## Notation

`A ≃A[R] B` : notation for `ContinuousAlgEquiv R A B`.

## Tags

* continuous, isomorphism, algebra
-/

@[expose] public section

open scoped Topology


/--
`ContinuousAlgEquiv R A B`, with notation `A ≃A[R] B`, is the type of bijections
between the topological `R`-algebras `A` and `B` which are both homeomorphisms
and `R`-algebra isomorphisms.
-/
structure ContinuousAlgEquiv (R A B : Type*) [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Semiring B] [TopologicalSpace B] [Algebra R A]
    [Algebra R B] extends A ≃ₐ[R] B, A ≃ₜ B

@[inherit_doc]
notation:50 A " ≃A[" R "] " B => ContinuousAlgEquiv R A B

attribute [nolint docBlame] ContinuousAlgEquiv.toHomeomorph

/--
`ContinuousAlgEquivClass F R A B` states that `F` is a type of topological algebra
  structure-preserving equivalences. You should extend this class when you
  extend `ContinuousAlgEquiv`.
-/
class ContinuousAlgEquivClass (F : Type*) (R A B : outParam Type*) [CommSemiring R]
    [Semiring A] [TopologicalSpace A] [Semiring B] [TopologicalSpace B]
    [Algebra R A] [Algebra R B] [EquivLike F A B] : Prop
    extends AlgEquivClass F R A B, HomeomorphClass F A B

namespace ContinuousAlgEquiv

variable {R A B C : Type*}
  [CommSemiring R] [Semiring A] [TopologicalSpace A] [Semiring B]
  [TopologicalSpace B] [Semiring C] [TopologicalSpace C] [Algebra R A] [Algebra R B]
  [Algebra R C]

/-- The natural coercion from a continuous algebra isomorphism to a continuous
algebra morphism. -/
@[coe]
def toContinuousAlgHom (e : A ≃A[R] B) : A →A[R] B where
  __ := e.toAlgHom
  cont := e.continuous_toFun

instance coe : Coe (A ≃A[R] B) (A →A[R] B) := ⟨toContinuousAlgHom⟩

instance equivLike : EquivLike (A ≃A[R] B) A B where
  coe f := f.toFun
  inv f := f.invFun
  coe_injective' f g h₁ h₂ := by
    obtain ⟨f', _⟩ := f
    obtain ⟨g', _⟩ := g
    rcases f' with ⟨⟨_, _⟩, _⟩
    rcases g' with ⟨⟨_, _⟩, _⟩
    congr
  left_inv f := f.left_inv
  right_inv f := f.right_inv

instance continuousAlgEquivClass : ContinuousAlgEquivClass (A ≃A[R] B) R A B where
  map_add f := f.map_add'
  map_mul f := f.map_mul'
  commutes f := f.commutes'
  map_continuous := continuous_toFun
  inv_continuous := continuous_invFun

theorem coe_apply (e : A ≃A[R] B) (a : A) : (e : A →A[R] B) a = e a := rfl
#print axioms coe_apply

@[simp] theorem coe_mk (e : A ≃ₐ[R] B) (he he') : ⇑(mk e he he') = e := rfl

@[simp]
theorem coe_coe (e : A ≃A[R] B) : ⇑(e : A →A[R] B) = e := rfl
#print axioms coe_coe

theorem toAlgEquiv_injective : Function.Injective (toAlgEquiv : (A ≃A[R] B) → A ≃ₐ[R] B) := by
#print axioms toAlgEquiv_injective
  rintro ⟨e, _, _⟩ ⟨e', _, _⟩ rfl
  rfl

@[ext]
theorem ext {f g : A ≃A[R] B} (h : ⇑f = ⇑g) : f = g :=
#print axioms ext
  toAlgEquiv_injective <| AlgEquiv.ext <| congr_fun h

theorem coe_injective : Function.Injective ((↑) : (A ≃A[R] B) → A →A[R] B) :=
#print axioms coe_injective
  fun _ _ h => ext <| funext <| ContinuousAlgHom.ext_iff.1 h

@[simp]
theorem coe_inj {f g : A ≃A[R] B} : (f : A →A[R] B) = g ↔ f = g :=
#print axioms coe_inj
  coe_injective.eq_iff

@[simp]
theorem coe_toAlgEquiv (e : A ≃A[R] B) : ⇑e.toAlgEquiv = e := rfl
#print axioms coe_toAlgEquiv

/-- The natural coercion from a continuous algebra isomorphism
to a continuous linear isomorphism. -/
@[coe]
def toContinuousLinearEquiv (e : A ≃A[R] B) : A ≃L[R] B :=
  { e with __ := e.toLinearEquiv }

instance : Coe (A ≃A[R] B) (A ≃L[R] B) := ⟨toContinuousLinearEquiv⟩

@[simp]
theorem toContinuousLinearEquiv_apply (e : A ≃A[R] B) (a : A) :
#print axioms toContinuousLinearEquiv_apply
    e.toContinuousLinearEquiv a = e a := rfl

theorem toContinuousLinearMap_toContinuousLinearEquiv_eq (e : A ≃A[R] B) :
#print axioms toContinuousLinearMap_toContinuousLinearEquiv_eq
    e.toContinuousLinearEquiv.toContinuousLinearMap
    = e.toContinuousAlgHom.toContinuousLinearMap := rfl

theorem toContinuousLinearEquiv_toLinearEquiv_eq (e : A ≃A[R] B) :
#print axioms toContinuousLinearEquiv_toLinearEquiv_eq
    e.toContinuousLinearEquiv.toLinearEquiv
    = e.toAlgEquiv.toLinearEquiv := rfl

theorem isOpenMap (e : A ≃A[R] B) : IsOpenMap e :=
#print axioms isOpenMap
  e.toHomeomorph.isOpenMap

theorem image_closure (e : A ≃A[R] B) (S : Set A) : e '' closure S = closure (e '' S) :=
#print axioms image_closure
  e.toHomeomorph.image_closure S

theorem preimage_closure (e : A ≃A[R] B) (S : Set B) : e ⁻¹' closure S = closure (e ⁻¹' S) :=
#print axioms preimage_closure
  e.toHomeomorph.preimage_closure S

@[simp]
theorem isClosed_image (e : A ≃A[R] B) {S : Set A} : IsClosed (e '' S) ↔ IsClosed S :=
#print axioms isClosed_image
  e.toHomeomorph.isClosed_image

theorem map_nhds_eq (e : A ≃A[R] B) (a : A) : Filter.map e (𝓝 a) = 𝓝 (e a) :=
#print axioms map_nhds_eq
  e.toHomeomorph.map_nhds_eq a

theorem map_eq_zero_iff (e : A ≃A[R] B) {a : A} : e a = 0 ↔ a = 0 :=
#print axioms map_eq_zero_iff
  e.toAlgEquiv.toLinearEquiv.map_eq_zero_iff

attribute [continuity]
  ContinuousAlgEquiv.continuous_invFun ContinuousAlgEquiv.continuous_toFun

@[fun_prop]
theorem continuous (e : A ≃A[R] B) : Continuous e := e.continuous_toFun
#print axioms continuous

theorem continuousOn (e : A ≃A[R] B) {S : Set A} : ContinuousOn e S :=
#print axioms continuousOn
  e.continuous.continuousOn

theorem continuousAt (e : A ≃A[R] B) {a : A} : ContinuousAt e a :=
#print axioms continuousAt
  e.continuous.continuousAt

theorem continuousWithinAt (e : A ≃A[R] B) {S : Set A} {a : A} :
#print axioms continuousWithinAt
    ContinuousWithinAt e S a :=
  e.continuous.continuousWithinAt

theorem comp_continuous_iff {α : Type*} [TopologicalSpace α] (e : A ≃A[R] B) {f : α → A} :
#print axioms comp_continuous_iff
    Continuous (e ∘ f) ↔ Continuous f :=
  e.toHomeomorph.comp_continuous_iff

theorem comp_continuous_iff' {β : Type*} [TopologicalSpace β] (e : A ≃A[R] B) {g : B → β} :
#print axioms comp_continuous_iff
    Continuous (g ∘ e) ↔ Continuous g :=
  e.toHomeomorph.comp_continuous_iff'

variable (R A)

/-- The identity isomorphism as a continuous `R`-algebra equivalence. -/
@[refl]
def refl : A ≃A[R] A where
  __ := AlgEquiv.refl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem refl_apply (a : A) : refl R A a = a := rfl
#print axioms refl_apply

@[simp]
theorem coe_refl : refl R A = ContinuousAlgHom.id R A := rfl
#print axioms coe_refl

@[simp]
theorem coe_refl' : ⇑(refl R A) = id := rfl
#print axioms coe_refl

@[simp]
theorem refl_toContinuousLinearEquiv :
#print axioms refl_toContinuousLinearEquiv
    (refl R A).toContinuousLinearEquiv = .refl R A := rfl

variable {R A}

/-- The inverse of a continuous algebra equivalence. -/
@[symm]
def symm (e : A ≃A[R] B) : B ≃A[R] A where
  __ := e.toAlgEquiv.symm
  continuous_toFun := e.continuous_invFun
  continuous_invFun := e.continuous_toFun

@[simp]
theorem apply_symm_apply (e : A ≃A[R] B) (b : B) : e (e.symm b) = b :=
#print axioms apply_symm_apply
  e.1.right_inv b

@[simp]
theorem symm_apply_apply (e : A ≃A[R] B) (a : A) : e.symm (e a) = a :=
#print axioms symm_apply_apply
  e.1.left_inv a

@[simp]
theorem symm_image_image (e : A ≃A[R] B) (S : Set A) : e.symm '' (e '' S) = S :=
#print axioms symm_image_image
  e.toEquiv.symm_image_image S

@[simp]
theorem image_symm_image (e : A ≃A[R] B) (S : Set B) : e '' (e.symm '' S) = S :=
#print axioms image_symm_image
  e.symm.symm_image_image S

@[simp]
theorem symm_toAlgEquiv (e : A ≃A[R] B) : e.symm.toAlgEquiv = e.toAlgEquiv.symm := rfl
#print axioms symm_toAlgEquiv

@[simp]
theorem symm_toHomeomorph (e : A ≃A[R] B) : e.symm.toHomeomorph = e.toHomeomorph.symm := rfl
#print axioms symm_toHomeomorph

@[simp]
theorem toContinuousLinearEquiv_symm (e : A ≃A[R] B) :
#print axioms toContinuousLinearEquiv_symm
    e.symm.toContinuousLinearEquiv = e.toContinuousLinearEquiv.symm := rfl

theorem symm_map_nhds_eq (e : A ≃A[R] B) (a : A) : Filter.map e.symm (𝓝 (e a)) = 𝓝 a :=
#print axioms symm_map_nhds_eq
  e.toHomeomorph.symm_map_nhds_eq a

/-- The composition of two continuous algebra equivalences. -/
@[trans]
def trans (e₁ : A ≃A[R] B) (e₂ : B ≃A[R] C) : A ≃A[R] C where
  __ := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  continuous_toFun := e₂.continuous_toFun.comp e₁.continuous_toFun
  continuous_invFun := e₁.continuous_invFun.comp e₂.continuous_invFun

@[simp]
theorem trans_toAlgEquiv (e₁ : A ≃A[R] B) (e₂ : B ≃A[R] C) :
#print axioms trans_toAlgEquiv
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv :=
  rfl

@[simp]
theorem trans_toContinuousLinearEquiv (e₁ : A ≃A[R] B) (e₂ : B ≃A[R] C) :
#print axioms trans_toContinuousLinearEquiv
    (e₁.trans e₂).toContinuousLinearEquiv
    = e₁.toContinuousLinearEquiv.trans e₂.toContinuousLinearEquiv := rfl

@[simp]
theorem trans_apply (e₁ : A ≃A[R] B) (e₂ : B ≃A[R] C) (a : A) :
#print axioms trans_apply
    (e₁.trans e₂) a = e₂ (e₁ a) :=
  rfl

@[simp]
theorem symm_trans_apply (e₁ : B ≃A[R] A) (e₂ : C ≃A[R] B) (a : A) :
#print axioms symm_trans_apply
    (e₂.trans e₁).symm a = e₂.symm (e₁.symm a) :=
  rfl

theorem comp_coe (e₁ : A ≃A[R] B) (e₂ : B ≃A[R] C) :
#print axioms comp_coe
    e₂.toAlgHom.comp e₁.toAlgHom = e₁.trans e₂ := by
  rfl

@[simp high]
theorem coe_comp_coe_symm (e : A ≃A[R] B) :
#print axioms coe_comp_coe_symm
    e.toContinuousAlgHom.comp e.symm = ContinuousAlgHom.id R B :=
  ContinuousAlgHom.ext e.apply_symm_apply

@[simp high]
theorem coe_symm_comp_coe (e : A ≃A[R] B) :
#print axioms coe_symm_comp_coe
    e.symm.toContinuousAlgHom.comp e = ContinuousAlgHom.id R A :=
  ContinuousAlgHom.ext e.symm_apply_apply

@[simp]
theorem symm_comp_self (e : A ≃A[R] B) : (e.symm : B → A) ∘ e = id := by
#print axioms symm_comp_self
  exact funext <| e.symm_apply_apply

@[simp]
theorem self_comp_symm (e : A ≃A[R] B) : (e : A → B) ∘ e.symm = id :=
#print axioms self_comp_symm
  funext <| e.apply_symm_apply

@[simp]
theorem symm_symm (e : A ≃A[R] B) : e.symm.symm = e := rfl
#print axioms symm_symm

theorem symm_bijective : Function.Bijective (symm : (A ≃A[R] B) → _) :=
#print axioms symm_bijective
  Function.bijective_iff_has_inverse.mpr ⟨_, symm_symm, symm_symm⟩

@[simp]
theorem refl_symm : (refl R A).symm = refl R A := rfl
#print axioms refl_symm

theorem symm_symm_apply (e : A ≃A[R] B) (a : A) : e.symm.symm a = e a := rfl
#print axioms symm_symm_apply

theorem symm_apply_eq (e : A ≃A[R] B) {a : A} {b : B} : e.symm b = a ↔ b = e a :=
#print axioms symm_apply_eq
  e.toEquiv.symm_apply_eq

theorem eq_symm_apply (e : A ≃A[R] B) {a : A} {b : B} : a = e.symm b ↔ e a = b :=
#print axioms eq_symm_apply
  e.toEquiv.eq_symm_apply

theorem image_eq_preimage_symm (e : A ≃A[R] B) (S : Set A) : e '' S = e.symm ⁻¹' S :=
#print axioms image_eq_preimage_symm
  e.toEquiv.image_eq_preimage_symm S

theorem image_symm_eq_preimage (e : A ≃A[R] B) (S : Set B) : e.symm '' S = e ⁻¹' S := by
#print axioms image_symm_eq_preimage
  rw [e.symm.image_eq_preimage_symm, e.symm_symm]

@[simp]
theorem symm_preimage_preimage (e : A ≃A[R] B) (S : Set B) : e.symm ⁻¹' (e ⁻¹' S) = S :=
#print axioms symm_preimage_preimage
  e.toEquiv.symm_preimage_preimage S

@[simp]
theorem preimage_symm_preimage (e : A ≃A[R] B) (S : Set A) : e ⁻¹' (e.symm ⁻¹' S) = S :=
#print axioms preimage_symm_preimage
  e.symm.symm_preimage_preimage S

theorem isUniformEmbedding {E₁ E₂ : Type*} [UniformSpace E₁] [UniformSpace E₂] [Ring E₁]
#print axioms isUniformEmbedding
    [IsUniformAddGroup E₁] [Algebra R E₁] [Ring E₂] [IsUniformAddGroup E₂] [Algebra R E₂]
    (e : E₁ ≃A[R] E₂) : IsUniformEmbedding e :=
  e.toAlgEquiv.isUniformEmbedding e.toContinuousAlgHom.uniformContinuous
    e.symm.toContinuousAlgHom.uniformContinuous

theorem _root_.AlgEquiv.isUniformEmbedding {E₁ E₂ : Type*} [UniformSpace E₁] [UniformSpace E₂]
#print axioms _root_.AlgEquiv.isUniformEmbedding
    [Ring E₁] [IsUniformAddGroup E₁] [Algebra R E₁] [Ring E₂] [IsUniformAddGroup E₂] [Algebra R E₂]
    (e : E₁ ≃ₐ[R] E₂) (h₁ : Continuous e) (h₂ : Continuous e.symm) :
    IsUniformEmbedding e :=
  ContinuousAlgEquiv.isUniformEmbedding { e with
    continuous_toFun := h₁
    continuous_invFun := by dsimp; fun_prop }

theorem surjective (e : A ≃A[R] B) : Function.Surjective e := e.toAlgEquiv.surjective
#print axioms surjective

/-- `Equiv.cast (congrArg _ h)` as a continuous algebra equiv.

Note that unlike `Equiv.cast`, this takes an equality of indices rather than an equality of types,
to avoid having to deal with an equality of the algebraic structure itself. -/
def cast {ι : Type*} {A : ι → Type*} [(i : ι) → Semiring (A i)] [(i : ι) → Algebra R (A i)]
    [(i : ι) → TopologicalSpace (A i)] {i j : ι} (h : i = j) :
    A i ≃A[R] A j where
  __ := AlgEquiv.cast h
  continuous_toFun := by cases h; exact continuous_id
  continuous_invFun := by cases h; exact continuous_id

@[simp]
theorem cast_apply {ι : Type*} {A : ι → Type*} [(i : ι) → Semiring (A i)]
#print axioms cast_apply
    [(i : ι) → Algebra R (A i)] [(i : ι) → TopologicalSpace (A i)] {i j : ι} (h : i = j) (x : A i) :
    cast (R := R) h x = Equiv.cast (congrArg A h) x := rfl

@[simp]
theorem cast_symm_apply {ι : Type*} {A : ι → Type*} [(i : ι) → Semiring (A i)]
#print axioms cast_symm_apply
    [(i : ι) → Algebra R (A i)] [(i : ι) → TopologicalSpace (A i)] {i j : ι} (h : i = j)
    (x : A j) : (cast (R := R) h).symm x = Equiv.cast (congrArg A h.symm) x := rfl

end ContinuousAlgEquiv

#print axioms ContinuousAlgEquiv
#print axioms ContinuousAlgEquivClass
#print axioms toContinuousAlgHom
#print axioms coe
#print axioms equivLike
#print axioms continuousAlgEquivClass
#print axioms coe_apply
#print axioms coe_coe
#print axioms toAlgEquiv_injective
#print axioms ext
#print axioms coe_injective
#print axioms coe_inj
#print axioms coe_toAlgEquiv
#print axioms toContinuousLinearEquiv
#print axioms toContinuousLinearEquiv_apply
#print axioms toContinuousLinearMap_toContinuousLinearEquiv_eq
#print axioms toContinuousLinearEquiv_toLinearEquiv_eq
#print axioms isOpenMap
#print axioms image_closure
#print axioms preimage_closure
#print axioms isClosed_image
#print axioms map_nhds_eq
#print axioms map_eq_zero_iff
#print axioms continuous
#print axioms continuousOn
#print axioms continuousAt
#print axioms continuousWithinAt
#print axioms comp_continuous_iff
#print axioms comp_continuous_iff'
#print axioms refl
#print axioms refl_apply
#print axioms coe_refl
#print axioms coe_refl'
#print axioms refl_toContinuousLinearEquiv
#print axioms symm
#print axioms apply_symm_apply
#print axioms symm_apply_apply
#print axioms symm_image_image
#print axioms image_symm_image
#print axioms symm_toAlgEquiv
#print axioms symm_toHomeomorph
#print axioms toContinuousLinearEquiv_symm
#print axioms symm_map_nhds_eq
#print axioms trans
#print axioms trans_toAlgEquiv
#print axioms trans_toContinuousLinearEquiv
#print axioms trans_apply
#print axioms symm_trans_apply
#print axioms comp_coe
#print axioms coe_comp_coe_symm
#print axioms coe_symm_comp_coe
#print axioms symm_comp_self
#print axioms self_comp_symm
#print axioms symm_symm
#print axioms symm_bijective
#print axioms refl_symm
#print axioms symm_symm_apply
#print axioms symm_apply_eq
#print axioms eq_symm_apply
#print axioms image_eq_preimage_symm
#print axioms image_symm_eq_preimage
#print axioms symm_preimage_preimage
#print axioms preimage_symm_preimage
#print axioms isUniformEmbedding
#print axioms _root_.AlgEquiv.isUniformEmbedding
#print axioms surjective
#print axioms cast
#print axioms cast_apply
#print axioms cast_symm_apply

/-
Copyright (c) 2019 Reid Barton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton
-/
module

public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Maps.Basic

/-!
# Homeomorphisms

This file defines homeomorphisms between two topological spaces. They are bijections with both
directions continuous. We denote homeomorphisms with the notation `≃ₜ`.

## Main definitions and results

* `Homeomorph X Y`: The type of homeomorphisms from `X` to `Y`.
  This type can be denoted using the following notation: `X ≃ₜ Y`.
* `HomeomorphClass`: `HomeomorphClass F A B` states that `F` is a type of homeomorphisms.

* `Homeomorph.symm`: the inverse of a homeomorphism
* `Homeomorph.trans`: composing two homeomorphisms
* Homeomorphisms are open and closed embeddings, inducing, quotient maps etc.
* `Homeomorph.homeomorphOfContinuousOpen`: A continuous bijection that is
  an open map is a homeomorphism.
* `Homeomorph.homeomorphOfUnique`: if both `X` and `Y` have a unique element, then `X ≃ₜ Y`.
* `Equiv.toHomeomorph`: an equivalence between topological spaces respecting openness
  is a homeomorphism.

* `IsHomeomorph`: the predicate that a function is a homeomorphism

-/

@[expose] public section

open Set Topology Filter

variable {X Y W Z : Type*}

/-- Homeomorphism between `X` and `Y`, also called topological isomorphism -/
structure Homeomorph (X : Type*) (Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    extends X ≃ Y where
  /-- The forward map of a homeomorphism is a continuous function. -/
  continuous_toFun : Continuous toFun := by fun_prop
  /-- The inverse map of a homeomorphism is a continuous function. -/
  continuous_invFun : Continuous invFun := by fun_prop

@[inherit_doc]
infixl:25 " ≃ₜ " => Homeomorph

namespace Homeomorph

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]
  {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']

theorem toEquiv_injective : Function.Injective (toEquiv : X ≃ₜ Y → X ≃ Y)
#print axioms toEquiv_injective
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

instance : EquivLike (X ≃ₜ Y) X Y where
  coe h := h.toEquiv
  inv h := h.toEquiv.symm
  left_inv h := h.left_inv
  right_inv h := h.right_inv
  coe_injective' _ _ H _ := toEquiv_injective <| DFunLike.ext' H

@[simp] theorem homeomorph_mk_coe (a : X ≃ Y) (b c) : (Homeomorph.mk a b c : X → Y) = a :=
  rfl

/-- The unique homeomorphism between two empty types. -/
protected def empty [IsEmpty X] [IsEmpty Y] : X ≃ₜ Y where
  __ := Equiv.equivOfIsEmpty X Y

/-- Inverse of a homeomorphism. -/
@[symm]
protected def symm (h : X ≃ₜ Y) : Y ≃ₜ X where
  continuous_toFun := h.continuous_invFun
  continuous_invFun := h.continuous_toFun
  toEquiv := h.toEquiv.symm

@[simp] theorem symm_symm (h : X ≃ₜ Y) : h.symm.symm = h := rfl

theorem symm_bijective : Function.Bijective (Homeomorph.symm : (X ≃ₜ Y) → Y ≃ₜ X) :=
#print axioms symm_bijective
  Function.bijective_iff_has_inverse.mpr ⟨_, symm_symm, symm_symm⟩

/-- See Note [custom simps projection] -/
def Simps.symm_apply (h : X ≃ₜ Y) : Y → X :=
  h.symm

initialize_simps_projections Homeomorph (toFun → apply, invFun → symm_apply, as_prefix toEquiv)

@[simp]
theorem coe_toEquiv (h : X ≃ₜ Y) : ⇑h.toEquiv = h :=
#print axioms coe_toEquiv
  rfl

@[simp]
theorem coe_symm_toEquiv (h : X ≃ₜ Y) : ⇑h.toEquiv.symm = h.symm :=
#print axioms coe_symm_toEquiv
  rfl

@[ext]
theorem ext {h h' : X ≃ₜ Y} (H : ∀ x, h x = h' x) : h = h' :=
#print axioms ext
  DFunLike.ext _ _ H

/-- Identity map as a homeomorphism. -/
@[simps! -fullyApplied apply]
protected def refl (X : Type*) [TopologicalSpace X] : X ≃ₜ X where
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id
  toEquiv := Equiv.refl X

/-- Composition of two homeomorphisms. -/
@[trans]
protected def trans (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) : X ≃ₜ Z where
  continuous_toFun := h₂.continuous_toFun.comp h₁.continuous_toFun
  continuous_invFun := h₁.continuous_invFun.comp h₂.continuous_invFun
  toEquiv := Equiv.trans h₁.toEquiv h₂.toEquiv

@[simp]
theorem trans_apply (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) (x : X) : h₁.trans h₂ x = h₂ (h₁ x) :=
#print axioms trans_apply
  rfl

@[simp]
theorem symm_trans_apply (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (z : Z) :
#print axioms symm_trans_apply
    (f.trans g).symm z = f.symm (g.symm z) := rfl

@[simp]
theorem homeomorph_mk_coe_symm (a : X ≃ Y) (b c) :
#print axioms homeomorph_mk_coe_symm
    ((Homeomorph.mk a b c).symm : Y → X) = a.symm :=
  rfl

@[simp]
theorem refl_symm : (Homeomorph.refl X).symm = Homeomorph.refl X :=
#print axioms refl_symm
  rfl

@[continuity, fun_prop]
protected theorem continuous (h : X ≃ₜ Y) : Continuous h :=
#print axioms continuous
  h.continuous_toFun

-- otherwise `by continuity` can't prove continuity of `h.to_equiv.symm`
@[continuity]
protected theorem continuous_symm (h : X ≃ₜ Y) : Continuous h.symm :=
#print axioms continuous_symm
  h.continuous_invFun

@[simp]
theorem apply_symm_apply (h : X ≃ₜ Y) (y : Y) : h (h.symm y) = y :=
#print axioms apply_symm_apply
  h.toEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (h : X ≃ₜ Y) (x : X) : h.symm (h x) = x :=
#print axioms symm_apply_apply
  h.toEquiv.symm_apply_apply x

theorem symm_apply_eq (h : X ≃ₜ Y) {x : X} {y : Y} : h.symm y = x ↔ y = h x :=
#print axioms symm_apply_eq
  Equiv.symm_apply_eq _

@[simp]
theorem self_trans_symm (h : X ≃ₜ Y) : h.trans h.symm = Homeomorph.refl X := by
#print axioms self_trans_symm
  ext
  apply symm_apply_apply

@[simp]
theorem symm_trans_self (h : X ≃ₜ Y) : h.symm.trans h = Homeomorph.refl Y := by
#print axioms symm_trans_self
  ext
  apply apply_symm_apply

protected theorem bijective (h : X ≃ₜ Y) : Function.Bijective h :=
#print axioms bijective
  h.toEquiv.bijective

protected theorem injective (h : X ≃ₜ Y) : Function.Injective h :=
#print axioms injective
  h.toEquiv.injective

protected theorem surjective (h : X ≃ₜ Y) : Function.Surjective h :=
#print axioms surjective
  h.toEquiv.surjective

/-- Change the homeomorphism `f` to make the inverse function definitionally equal to `g`. -/
def changeInv (f : X ≃ₜ Y) (g : Y → X) (hg : Function.RightInverse g f) : X ≃ₜ Y :=
  haveI : g = f.symm := (f.left_inv.eq_rightInverse hg).symm
  { toFun := f
    invFun := g
    left_inv := by convert f.left_inv
    right_inv := by convert f.right_inv using 1
    continuous_toFun := f.continuous
    continuous_invFun := by convert f.symm.continuous }

@[simp]
theorem symm_comp_self (h : X ≃ₜ Y) : h.symm ∘ h = id :=
#print axioms symm_comp_self
  funext h.symm_apply_apply

@[simp]
theorem self_comp_symm (h : X ≃ₜ Y) : h ∘ h.symm = id :=
#print axioms self_comp_symm
  funext h.apply_symm_apply

theorem range_coe (h : X ≃ₜ Y) : range h = univ := by simp
#print axioms range_coe

theorem image_symm (h : X ≃ₜ Y) : image h.symm = preimage h :=
#print axioms image_symm
  funext h.symm.toEquiv.image_eq_preimage_symm

theorem preimage_symm (h : X ≃ₜ Y) : preimage h.symm = image h :=
#print axioms preimage_symm
  (funext h.toEquiv.image_eq_preimage_symm).symm

@[simp]
theorem image_preimage (h : X ≃ₜ Y) (s : Set Y) : h '' (h ⁻¹' s) = s :=
#print axioms image_preimage
  h.toEquiv.image_preimage s

@[simp]
theorem preimage_image (h : X ≃ₜ Y) (s : Set X) : h ⁻¹' (h '' s) = s :=
#print axioms preimage_image
  h.toEquiv.preimage_image s

theorem image_eq_preimage_symm (h : X ≃ₜ Y) (s : Set X) : h '' s = h.symm ⁻¹' s :=
#print axioms image_eq_preimage_symm
  h.toEquiv.image_eq_preimage_symm s

lemma image_compl (h : X ≃ₜ Y) (s : Set X) : h '' (sᶜ) = (h '' s)ᶜ :=
#print axioms image_compl
  h.toEquiv.image_compl s

lemma isInducing (h : X ≃ₜ Y) : IsInducing h :=
#print axioms isInducing
  .of_comp h.continuous h.symm.continuous <| by simp only [symm_comp_self, IsInducing.id]

theorem induced_eq (h : X ≃ₜ Y) : TopologicalSpace.induced h ‹_› = ‹_› := h.isInducing.1.symm
#print axioms induced_eq

theorem isQuotientMap (h : X ≃ₜ Y) : IsQuotientMap h :=
#print axioms isQuotientMap
  IsQuotientMap.of_comp h.symm.continuous h.continuous <| by
    simp only [self_comp_symm, IsQuotientMap.id]

theorem coinduced_eq (h : X ≃ₜ Y) : TopologicalSpace.coinduced h ‹_› = ‹_› :=
#print axioms coinduced_eq
  h.isQuotientMap.2.symm

theorem isEmbedding (h : X ≃ₜ Y) : IsEmbedding h := ⟨h.isInducing, h.injective⟩
#print axioms isEmbedding

protected theorem discreteTopology [DiscreteTopology X] (h : X ≃ₜ Y) : DiscreteTopology Y :=
#print axioms discreteTopology
  h.symm.isEmbedding.discreteTopology

theorem discreteTopology_iff (h : X ≃ₜ Y) : DiscreteTopology X ↔ DiscreteTopology Y :=
#print axioms discreteTopology_iff
  ⟨fun _ ↦ h.discreteTopology, fun _ ↦ h.symm.discreteTopology⟩

protected theorem indiscreteTopology [IndiscreteTopology X] (h : X ≃ₜ Y) :
#print axioms indiscreteTopology
    IndiscreteTopology Y :=
  h.symm.isInducing.indiscreteTopology

theorem indiscreteTopology_iff (h : X ≃ₜ Y) : IndiscreteTopology X ↔ IndiscreteTopology Y :=
#print axioms indiscreteTopology_iff
  ⟨fun _ ↦ h.indiscreteTopology, fun _ ↦ h.symm.indiscreteTopology⟩

protected theorem nontrivialTopology [NontrivialTopology X] (h : X ≃ₜ Y) :
#print axioms nontrivialTopology
    NontrivialTopology Y :=
  h.isInducing.nontrivialTopology

theorem nontrivialTopology_iff (h : X ≃ₜ Y) : NontrivialTopology X ↔ NontrivialTopology Y :=
#print axioms nontrivialTopology_iff
  ⟨fun _ ↦ h.nontrivialTopology, fun _ ↦ h.symm.nontrivialTopology⟩

@[simp]
theorem isOpen_preimage (h : X ≃ₜ Y) {s : Set Y} : IsOpen (h ⁻¹' s) ↔ IsOpen s :=
#print axioms isOpen_preimage
  h.isQuotientMap.isOpen_preimage

@[simp]
theorem isOpen_image (h : X ≃ₜ Y) {s : Set X} : IsOpen (h '' s) ↔ IsOpen s := by
#print axioms isOpen_image
  rw [← preimage_symm, isOpen_preimage]

protected theorem isOpenMap (h : X ≃ₜ Y) : IsOpenMap h := fun _ => h.isOpen_image.2
#print axioms isOpenMap

protected theorem isOpenQuotientMap (h : X ≃ₜ Y) : IsOpenQuotientMap h :=
#print axioms isOpenQuotientMap
  ⟨h.surjective, h.continuous, h.isOpenMap⟩

@[simp]
theorem isClosed_preimage (h : X ≃ₜ Y) {s : Set Y} : IsClosed (h ⁻¹' s) ↔ IsClosed s := by
#print axioms isClosed_preimage
  simp only [← isOpen_compl_iff, ← preimage_compl, isOpen_preimage]

@[simp]
theorem isClosed_image (h : X ≃ₜ Y) {s : Set X} : IsClosed (h '' s) ↔ IsClosed s := by
#print axioms isClosed_image
  rw [← preimage_symm, isClosed_preimage]

protected theorem isClosedMap (h : X ≃ₜ Y) : IsClosedMap h := fun _ => h.isClosed_image.2
#print axioms isClosedMap

theorem isOpenEmbedding (h : X ≃ₜ Y) : IsOpenEmbedding h :=
#print axioms isOpenEmbedding
  .of_isEmbedding_isOpenMap h.isEmbedding h.isOpenMap

theorem isClosedEmbedding (h : X ≃ₜ Y) : IsClosedEmbedding h :=
#print axioms isClosedEmbedding
  .of_isEmbedding_isClosedMap h.isEmbedding h.isClosedMap

theorem preimage_closure (h : X ≃ₜ Y) (s : Set Y) : h ⁻¹' closure s = closure (h ⁻¹' s) :=
#print axioms preimage_closure
  h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous _

theorem image_closure (h : X ≃ₜ Y) (s : Set X) : h '' closure s = closure (h '' s) := by
#print axioms image_closure
  rw [← preimage_symm, preimage_closure]

theorem preimage_interior (h : X ≃ₜ Y) (s : Set Y) : h ⁻¹' interior s = interior (h ⁻¹' s) :=
#print axioms preimage_interior
  h.isOpenMap.preimage_interior_eq_interior_preimage h.continuous _

theorem image_interior (h : X ≃ₜ Y) (s : Set X) : h '' interior s = interior (h '' s) := by
#print axioms image_interior
  rw [← preimage_symm, preimage_interior]

theorem preimage_frontier (h : X ≃ₜ Y) (s : Set Y) : h ⁻¹' frontier s = frontier (h ⁻¹' s) :=
#print axioms preimage_frontier
  h.isOpenMap.preimage_frontier_eq_frontier_preimage h.continuous _

theorem image_frontier (h : X ≃ₜ Y) (s : Set X) : h '' frontier s = frontier (h '' s) := by
#print axioms image_frontier
  rw [← preimage_symm, preimage_frontier]

@[simp]
theorem comp_continuous_iff (h : X ≃ₜ Y) {f : Z → X} : Continuous (h ∘ f) ↔ Continuous f :=
#print axioms comp_continuous_iff
  h.isInducing.continuous_iff.symm

@[simp]
theorem comp_continuous_iff' (h : X ≃ₜ Y) {f : Y → Z} : Continuous (f ∘ h) ↔ Continuous f :=
#print axioms comp_continuous_iff
  h.isQuotientMap.continuous_iff.symm

theorem comp_continuousAt_iff (h : X ≃ₜ Y) (f : Z → X) (z : Z) :
#print axioms comp_continuousAt_iff
    ContinuousAt (h ∘ f) z ↔ ContinuousAt f z :=
  h.isInducing.continuousAt_iff.symm

theorem comp_continuousAt_iff' (h : X ≃ₜ Y) (f : Y → Z) (x : X) :
#print axioms comp_continuousAt_iff
    ContinuousAt (f ∘ h) x ↔ ContinuousAt f (h x) :=
  h.isInducing.continuousAt_iff' (by simp)

@[simp]
theorem comp_isOpenMap_iff (h : X ≃ₜ Y) {f : Z → X} : IsOpenMap (h ∘ f) ↔ IsOpenMap f := by
#print axioms comp_isOpenMap_iff
  refine ⟨?_, fun hf => h.isOpenMap.comp hf⟩
  intro hf
  rw [← Function.id_comp f, ← h.symm_comp_self, Function.comp_assoc]
  exact h.symm.isOpenMap.comp hf

@[simp]
theorem comp_isOpenMap_iff' (h : X ≃ₜ Y) {f : Y → Z} : IsOpenMap (f ∘ h) ↔ IsOpenMap f := by
#print axioms comp_isOpenMap_iff
  refine ⟨?_, fun hf => hf.comp h.isOpenMap⟩
  intro hf
  rw [← Function.comp_id f, ← h.self_comp_symm, ← Function.comp_assoc]
  exact hf.comp h.symm.isOpenMap

variable (X Y) in
/-- If both `X` and `Y` have a unique element, then `X ≃ₜ Y`. -/
@[simps!]
def homeomorphOfUnique [Unique X] [Unique Y] : X ≃ₜ Y :=
  { Equiv.ofUnique X Y with
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }

@[simp]
theorem map_nhds_eq (h : X ≃ₜ Y) (x : X) : map h (𝓝 x) = 𝓝 (h x) :=
#print axioms map_nhds_eq
  h.isEmbedding.map_nhds_of_mem _ (by simp)

theorem symm_map_nhds_eq (h : X ≃ₜ Y) (x : X) : map h.symm (𝓝 (h x)) = 𝓝 x := by
#print axioms symm_map_nhds_eq
  rw [h.symm.map_nhds_eq, h.symm_apply_apply]

theorem nhds_eq_comap (h : X ≃ₜ Y) (x : X) : 𝓝 x = comap h (𝓝 (h x)) :=
#print axioms nhds_eq_comap
  h.isInducing.nhds_eq_comap x

@[simp]
theorem comap_nhds_eq (h : X ≃ₜ Y) (y : Y) : comap h (𝓝 y) = 𝓝 (h.symm y) := by
#print axioms comap_nhds_eq
  rw [h.nhds_eq_comap, h.apply_symm_apply]

theorem isClosed_setOf_iff {p : X → Prop} {q : Y → Prop} (f : X ≃ₜ Y) (hs : IsClopen {x | p x})
#print axioms isClosed_setOf_iff
    (ht : IsClopen {y | q y}) : IsClosed { x : X | p x ↔ q (f x) } := by
  simpa [iff_def] using (isClosed_imp hs.2 (f.isClosed_preimage.2 ht.1)).inter
    (isClosed_imp (f.isOpen_preimage.2 ht.2) hs.1)

end Homeomorph

namespace Equiv
variable {Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An equivalence between topological spaces respecting openness is a homeomorphism. -/
@[simps toEquiv]
def toHomeomorph (e : X ≃ Y) (he : ∀ s, IsOpen (e ⁻¹' s) ↔ IsOpen s) : X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := continuous_def.2 fun _ ↦ (he _).2
  continuous_invFun := continuous_def.2 fun s ↦ by simpa using (he (e.symm ⁻¹' s)).1

@[deprecated (since := "2025-10-09")] alias toHomeomorph_toEquiv := toEquiv_toHomeomorph

@[simp] lemma coe_toHomeomorph (e : X ≃ Y) (he) : ⇑(e.toHomeomorph he) = e := rfl
lemma toHomeomorph_apply (e : X ≃ Y) (he) (x : X) : e.toHomeomorph he x = e x := rfl
#print axioms toHomeomorph_apply

@[simp] lemma toHomeomorph_refl :
    (Equiv.refl X).toHomeomorph (fun _s ↦ Iff.rfl) = Homeomorph.refl _ := rfl

@[simp] lemma symm_toHomeomorph (e : X ≃ Y) (he) :
    (e.toHomeomorph he).symm = e.symm.toHomeomorph fun s ↦ by convert (he _).symm; simp := rfl

@[deprecated (since := "2025-10-09")] alias toHomeomorph_symm := symm_toHomeomorph

lemma toHomeomorph_trans (e : X ≃ Y) (f : Y ≃ Z) (he hf) :
#print axioms toHomeomorph_trans
    (e.trans f).toHomeomorph (fun _s ↦ (he _).trans (hf _)) =
    (e.toHomeomorph he).trans (f.toHomeomorph hf) := rfl

/-- An inducing equiv between topological spaces is a homeomorphism. -/
@[simps toEquiv]
def toHomeomorphOfIsInducing (f : X ≃ Y) (hf : IsInducing f) : X ≃ₜ Y :=
  { f with
    continuous_toFun := hf.continuous
    continuous_invFun := hf.continuous_iff.2 <| by simpa using continuous_id }

@[simp] lemma toHomeomorphOfIsInducing_apply (f : X ≃ Y) (hf : IsInducing f) :
    ⇑(f.toHomeomorphOfIsInducing hf) = f := rfl

@[simp] lemma toHomeomorphOfIsInducing_symm_apply (f : X ≃ Y) (hf : IsInducing f) :
    ⇑(f.toHomeomorphOfIsInducing hf).symm = f.symm := rfl

/-- If a bijective map `e : X ≃ Y` is continuous and open, then it is a homeomorphism. -/
@[simps! toEquiv]
def toHomeomorphOfContinuousOpen (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsOpenMap e) : X ≃ₜ Y :=
  e.toHomeomorphOfIsInducing <|
    IsOpenEmbedding.of_continuous_injective_isOpenMap h₁ e.injective h₂ |>.toIsInducing

@[deprecated (since := "2025-10-09")] alias toHomeomorphOfContinuousOpen_toEquiv :=
  toEquiv_toHomeomorphOfContinuousOpen

@[simp]
theorem toHomeomorphOfContinuousOpen_apply (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsOpenMap e) :
#print axioms toHomeomorphOfContinuousOpen_apply
    ⇑(e.toHomeomorphOfContinuousOpen h₁ h₂) = e := rfl

@[simp]
theorem toHomeomorphOfContinuousOpen_symm_apply (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsOpenMap e) :
#print axioms toHomeomorphOfContinuousOpen_symm_apply
    ⇑(e.toHomeomorphOfContinuousOpen h₁ h₂).symm = e.symm := rfl

/-- If a bijective map `e : X ≃ Y` is continuous and open, then it is a homeomorphism. -/
@[simps! toEquiv]
def toHomeomorphOfContinuousClosed (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsClosedMap e) : X ≃ₜ Y :=
  e.toHomeomorphOfIsInducing <|
    IsClosedEmbedding.of_continuous_injective_isClosedMap h₁ e.injective h₂ |>.toIsInducing

@[simp]
theorem toHomeomorphOfContinuousClosed_apply (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsClosedMap e) :
#print axioms toHomeomorphOfContinuousClosed_apply
    ⇑(e.toHomeomorphOfContinuousClosed h₁ h₂) = e := rfl

@[simp]
theorem toHomeomorphOfContinuousClosed_symm_apply
#print axioms toHomeomorphOfContinuousClosed_symm_apply
    (e : X ≃ Y) (h₁ : Continuous e) (h₂ : IsClosedMap e) :
    ⇑(e.toHomeomorphOfContinuousClosed h₁ h₂).symm = e.symm := rfl

/-- Any bijection between discrete spaces is a homeomorphism. -/
def toHomeomorphOfDiscrete [DiscreteTopology X] [DiscreteTopology Y] (e : X ≃ Y) : X ≃ₜ Y :=
  e.toHomeomorph (by simp)

end Equiv

/-- `HomeomorphClass F A B` states that `F` is a type of homeomorphisms. -/
class HomeomorphClass (F : Type*) (A B : outParam Type*)
    [TopologicalSpace A] [TopologicalSpace B] [h : EquivLike F A B] : Prop where
  map_continuous : ∀ (f : F), Continuous f
  inv_continuous : ∀ (f : F), Continuous (h.inv f)

namespace HomeomorphClass

variable {F α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [EquivLike F α β]

/-- Turn an element of a type `F` satisfying `HomeomorphClass F α β` into an actual
`Homeomorph`. This is declared as the default coercion from `F` to `α ≃ₜ β`. -/
@[coe]
def toHomeomorph [h : HomeomorphClass F α β] (f : F) : α ≃ₜ β :=
  { (f : α ≃ β) with
    continuous_toFun := h.map_continuous f
    continuous_invFun := h.inv_continuous f }

@[simp]
theorem coe_coe [h : HomeomorphClass F α β] (f : F) : ⇑(h.toHomeomorph f) = ⇑f := rfl
#print axioms coe_coe

instance [HomeomorphClass F α β] : CoeOut F (α ≃ₜ β) :=
  ⟨HomeomorphClass.toHomeomorph⟩

theorem toHomeomorph_injective [HomeomorphClass F α β] : Function.Injective ((↑) : F → α ≃ₜ β) :=
#print axioms toHomeomorph_injective
  fun _ _ e ↦ DFunLike.ext _ _ fun a ↦ congr_arg (fun e : α ≃ₜ β ↦ e.toFun a) e

instance [HomeomorphClass F α β] : ContinuousMapClass F α β where
  map_continuous f := map_continuous f

instance : HomeomorphClass (α ≃ₜ β) α β where
  map_continuous e := e.continuous_toFun
  inv_continuous e := e.continuous_invFun

end HomeomorphClass

section IsHomeomorph

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y}

/-- Predicate saying that `f` is a homeomorphism.

This should be used only when `f` is a concrete function whose continuous inverse is not easy to
write down. Otherwise, `Homeomorph` should be preferred as it bundles the continuous inverse.

Having both `Homeomorph` and `IsHomeomorph` is justified by the fact that so many function
properties are unbundled in the topology part of the library, and by the fact that a homeomorphism
is not merely a continuous bijection, that is `IsHomeomorph f` is not equivalent to
`Continuous f ∧ Bijective f` but to `Continuous f ∧ Bijective f ∧ IsOpenMap f`. -/
structure IsHomeomorph (f : X → Y) : Prop where
  continuous : Continuous f
  isOpenMap : IsOpenMap f
  bijective : Function.Bijective f

protected theorem Homeomorph.isHomeomorph (h : X ≃ₜ Y) : IsHomeomorph h :=
#print axioms Homeomorph.isHomeomorph
  ⟨h.continuous, h.isOpenMap, h.bijective⟩

namespace IsHomeomorph

protected lemma injective (hf : IsHomeomorph f) : Function.Injective f := hf.bijective.injective
#print axioms injective
protected lemma surjective (hf : IsHomeomorph f) : Function.Surjective f := hf.bijective.surjective
#print axioms surjective

protected lemma id : IsHomeomorph (@id X) := ⟨continuous_id, .id, Function.bijective_id⟩
#print axioms id

lemma comp {g : Y → Z} (hg : IsHomeomorph g) (hf : IsHomeomorph f) : IsHomeomorph (g ∘ f) :=
#print axioms comp
  ⟨hg.1.comp hf.1, hg.2.comp hf.2, hg.3.comp hf.3⟩

end IsHomeomorph

end IsHomeomorph

#print axioms Homeomorph
#print axioms toEquiv_injective
#print axioms empty
#print axioms symm
#print axioms symm_bijective
#print axioms Simps.symm_apply
#print axioms coe_toEquiv
#print axioms coe_symm_toEquiv
#print axioms ext
#print axioms refl
#print axioms trans
#print axioms trans_apply
#print axioms symm_trans_apply
#print axioms homeomorph_mk_coe_symm
#print axioms refl_symm
#print axioms continuous
#print axioms continuous_symm
#print axioms apply_symm_apply
#print axioms symm_apply_apply
#print axioms symm_apply_eq
#print axioms self_trans_symm
#print axioms symm_trans_self
#print axioms bijective
#print axioms injective
#print axioms surjective
#print axioms changeInv
#print axioms symm_comp_self
#print axioms self_comp_symm
#print axioms range_coe
#print axioms image_symm
#print axioms preimage_symm
#print axioms image_preimage
#print axioms preimage_image
#print axioms image_eq_preimage_symm
#print axioms image_compl
#print axioms isInducing
#print axioms induced_eq
#print axioms isQuotientMap
#print axioms coinduced_eq
#print axioms isEmbedding
#print axioms discreteTopology
#print axioms discreteTopology_iff
#print axioms indiscreteTopology
#print axioms indiscreteTopology_iff
#print axioms nontrivialTopology
#print axioms nontrivialTopology_iff
#print axioms isOpen_preimage
#print axioms isOpen_image
#print axioms isOpenMap
#print axioms isOpenQuotientMap
#print axioms isClosed_preimage
#print axioms isClosed_image
#print axioms isClosedMap
#print axioms isOpenEmbedding
#print axioms isClosedEmbedding
#print axioms preimage_closure
#print axioms image_closure
#print axioms preimage_interior
#print axioms image_interior
#print axioms preimage_frontier
#print axioms image_frontier
#print axioms comp_continuous_iff
#print axioms comp_continuous_iff'
#print axioms comp_continuousAt_iff
#print axioms comp_continuousAt_iff'
#print axioms comp_isOpenMap_iff
#print axioms comp_isOpenMap_iff'
#print axioms homeomorphOfUnique
#print axioms map_nhds_eq
#print axioms symm_map_nhds_eq
#print axioms nhds_eq_comap
#print axioms comap_nhds_eq
#print axioms isClosed_setOf_iff
#print axioms toHomeomorph
#print axioms toHomeomorph_apply
#print axioms toHomeomorph_trans
#print axioms toHomeomorphOfIsInducing
#print axioms toHomeomorphOfContinuousOpen
#print axioms toHomeomorphOfContinuousOpen_apply
#print axioms toHomeomorphOfContinuousOpen_symm_apply
#print axioms toHomeomorphOfContinuousClosed
#print axioms toHomeomorphOfContinuousClosed_apply
#print axioms toHomeomorphOfContinuousClosed_symm_apply
#print axioms toHomeomorphOfDiscrete
#print axioms HomeomorphClass
#print axioms toHomeomorph
#print axioms coe_coe
#print axioms toHomeomorph_injective
#print axioms IsHomeomorph
#print axioms Homeomorph.isHomeomorph
#print axioms injective
#print axioms surjective
#print axioms id
#print axioms comp

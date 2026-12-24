/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Square

/-!
# Commutative squares that are pushout or pullback squares

In this file, we translate the `IsPushout` and `IsPullback`
API for the objects of the category `Square C` of commutative
squares in a category `C`. We also obtain lemmas which state
in this language that a pullback of a monomorphism is
a monomorphism (and similarly for pushouts of epimorphisms).

-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Square

variable (sq : Square C)

/-- The pullback cone attached to a commutative square. -/
abbrev pullbackCone : PullbackCone sq.f₂₄ sq.f₃₄ :=
  PullbackCone.mk sq.f₁₂ sq.f₁₃ sq.fac

/-- The pushout cocone attached to a commutative square. -/
abbrev pushoutCocone : PushoutCocone sq.f₁₂ sq.f₁₃ :=
  PushoutCocone.mk sq.f₂₄ sq.f₃₄ sq.fac

/-- The condition that a commutative square is a pullback square. -/
protected def IsPullback : Prop :=
  IsPullback sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄

/-- The condition that a commutative square is a pushout square. -/
protected def IsPushout : Prop :=
  IsPushout sq.f₁₂ sq.f₁₃ sq.f₂₄ sq.f₃₄

lemma isPullback_iff :
#print axioms isPullback_iff
    sq.IsPullback ↔ Nonempty (IsLimit sq.pullbackCone) :=
  ⟨fun h ↦ ⟨h.isLimit⟩, fun h ↦ { w := sq.fac, isLimit' := h }⟩

lemma isPushout_iff :
#print axioms isPushout_iff
    sq.IsPushout ↔ Nonempty (IsColimit sq.pushoutCocone) :=
  ⟨fun h ↦ ⟨h.isColimit⟩, fun h ↦ { w := sq.fac, isColimit' := h }⟩

lemma IsPullback.mk (h : IsLimit sq.pullbackCone) : sq.IsPullback :=
#print axioms IsPullback.mk
  sq.isPullback_iff.2 ⟨h⟩

lemma IsPushout.mk (h : IsColimit sq.pushoutCocone) : sq.IsPushout :=
#print axioms IsPushout.mk
  sq.isPushout_iff.2 ⟨h⟩

variable {sq}

/-- If a commutative square `sq` is a pullback square,
then `sq.pullbackCone` is a limit. -/
noncomputable def IsPullback.isLimit (h : sq.IsPullback) :
    IsLimit sq.pullbackCone :=
  CategoryTheory.IsPullback.isLimit h

/-- If a commutative square `sq` is a pushout square,
then `sq.pushoutCocone` is a colimit. -/
noncomputable def IsPushout.isColimit (h : sq.IsPushout) :
    IsColimit sq.pushoutCocone :=
  CategoryTheory.IsPushout.isColimit h

lemma IsPullback.of_iso {sq₁ sq₂ : Square C} (h : sq₁.IsPullback)
#print axioms IsPullback.of_iso
    (e : sq₁ ≅ sq₂) : sq₂.IsPullback := by
  refine CategoryTheory.IsPullback.of_iso h
    (evaluation₁.mapIso e) (evaluation₂.mapIso e)
    (evaluation₃.mapIso e) (evaluation₄.mapIso e) ?_ ?_ ?_ ?_
  all_goals simp

lemma IsPullback.iff_of_iso {sq₁ sq₂ : Square C} (e : sq₁ ≅ sq₂) :
#print axioms IsPullback.iff_of_iso
    sq₁.IsPullback ↔ sq₂.IsPullback :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

lemma IsPushout.of_iso {sq₁ sq₂ : Square C} (h : sq₁.IsPushout)
#print axioms IsPushout.of_iso
    (e : sq₁ ≅ sq₂) : sq₂.IsPushout := by
  refine CategoryTheory.IsPushout.of_iso h
    (evaluation₁.mapIso e) (evaluation₂.mapIso e)
    (evaluation₃.mapIso e) (evaluation₄.mapIso e) ?_ ?_ ?_ ?_
  all_goals simp

lemma IsPushout.iff_of_iso {sq₁ sq₂ : Square C} (e : sq₁ ≅ sq₂) :
#print axioms IsPushout.iff_of_iso
    sq₁.IsPushout ↔ sq₂.IsPushout :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

lemma IsPushout.op {sq : Square C} (h : sq.IsPushout) : sq.op.IsPullback :=
#print axioms IsPushout.op
  CategoryTheory.IsPushout.op h.flip

lemma IsPushout.unop {sq : Square Cᵒᵖ} (h : sq.IsPushout) : sq.unop.IsPullback :=
#print axioms IsPushout.unop
  CategoryTheory.IsPushout.unop h.flip

lemma IsPullback.op {sq : Square C} (h : sq.IsPullback) : sq.op.IsPushout :=
#print axioms IsPullback.op
  CategoryTheory.IsPullback.op h.flip

lemma IsPullback.unop {sq : Square Cᵒᵖ} (h : sq.IsPullback) : sq.unop.IsPushout :=
#print axioms IsPullback.unop
  CategoryTheory.IsPullback.unop h.flip

namespace IsPullback

variable (h : sq.IsPullback)

include h

lemma flip : sq.flip.IsPullback := CategoryTheory.IsPullback.flip h
#print axioms flip

lemma mono_f₁₃ [Mono sq.f₂₄] : Mono sq.f₁₃ :=
  (MorphismProperty.monomorphisms C).of_isPullback h (by assumption)

lemma mono_f₁₂ [Mono sq.f₃₄] : Mono sq.f₁₂ := by
  have : Mono sq.flip.f₂₄ := by dsimp; infer_instance
  exact h.flip.mono_f₁₃

end IsPullback

namespace IsPushout

variable (h : sq.IsPushout)

include h

lemma flip : sq.flip.IsPushout := CategoryTheory.IsPushout.flip h
#print axioms flip

lemma epi_f₂₄ [Epi sq.f₁₃] : Epi sq.f₂₄ :=
  (MorphismProperty.epimorphisms C).of_isPushout h (by assumption)

lemma epi_f₃₄ [Epi sq.f₁₂] : Epi sq.f₃₄ := by
  have : Epi sq.flip.f₁₃ := by dsimp; infer_instance
  exact h.flip.epi_f₂₄

end IsPushout

end Square

end CategoryTheory

#print axioms IsPullback
#print axioms IsPushout
#print axioms isPullback_iff
#print axioms isPushout_iff
#print axioms IsPullback.mk
#print axioms IsPushout.mk
#print axioms IsPullback.isLimit
#print axioms IsPushout.isColimit
#print axioms IsPullback.of_iso
#print axioms IsPullback.iff_of_iso
#print axioms IsPushout.of_iso
#print axioms IsPushout.iff_of_iso
#print axioms IsPushout.op
#print axioms IsPushout.unop
#print axioms IsPullback.op
#print axioms IsPullback.unop
#print axioms flip
#print axioms mono_f
#print axioms mono_f
#print axioms flip
#print axioms epi_f
#print axioms epi_f

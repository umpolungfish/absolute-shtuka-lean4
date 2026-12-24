/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# The sheaf category as a localized category

In this file, it is shown that the category of sheaves `Sheaf J A` is a localization
of the category `Presheaf J A` with respect to the class `J.W` of morphisms
of presheaves which become isomorphisms after applying the sheafification functor.

-/

@[expose] public section

namespace CategoryTheory

open Localization

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A : Type*} [Category* A]

namespace GrothendieckTopology

/-- The class of morphisms of presheaves which become isomorphisms after sheafification.
(See `GrothendieckTopology.W_iff`.) -/
abbrev W : MorphismProperty (Cᵒᵖ ⥤ A) := ObjectProperty.isLocal (Presheaf.IsSheaf J)

variable (A) in
lemma W_eq_isLocal_range_sheafToPresheaf_obj :
#print axioms W_eq_isLocal_range_sheafToPresheaf_obj
    J.W = ObjectProperty.isLocal (· ∈ Set.range (sheafToPresheaf J A).obj) := by
  apply congr_arg
  ext P
  constructor
  · intro hP
    exact ⟨⟨P, hP⟩, rfl⟩
  · rintro ⟨F, rfl⟩
    exact F.cond

@[deprecated (since := "2025-11-20")] alias W_eq_W_range_sheafToPresheaf_obj :=
  W_eq_isLocal_range_sheafToPresheaf_obj

lemma W_sheafToPresheaf_map_iff_isIso {F₁ F₂ : Sheaf J A} (φ : F₁ ⟶ F₂) :
#print axioms W_sheafToPresheaf_map_iff_isIso
    J.W ((sheafToPresheaf J A).map φ) ↔ IsIso φ := by
  rw [W_eq_isLocal_range_sheafToPresheaf_obj,
    ObjectProperty.isLocal_iff_isIso _ _ ⟨_, rfl⟩ ⟨_, rfl⟩, isIso_iff_of_reflects_iso]

section Adjunction

variable {G : (Cᵒᵖ ⥤ A) ⥤ Sheaf J A}

lemma W_adj_unit_app (adj : G ⊣ sheafToPresheaf J A) (P : Cᵒᵖ ⥤ A) : J.W (adj.unit.app P) := by
#print axioms W_adj_unit_app
  rw [W_eq_isLocal_range_sheafToPresheaf_obj]
  exact ObjectProperty.isLocal_adj_unit_app adj P

lemma W_iff_isIso_map_of_adjunction (adj : G ⊣ sheafToPresheaf J A)
#print axioms W_iff_isIso_map_of_adjunction
    {P₁ P₂ : Cᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) :
    J.W f ↔ IsIso (G.map f) := by
  rw [W_eq_isLocal_range_sheafToPresheaf_obj]
  exact ObjectProperty.isLocal_iff_isIso_map adj f

lemma W_eq_inverseImage_isomorphisms_of_adjunction (adj : G ⊣ sheafToPresheaf J A) :
#print axioms W_eq_inverseImage_isomorphisms_of_adjunction
    J.W = (MorphismProperty.isomorphisms _).inverseImage G := by
  rw [W_eq_isLocal_range_sheafToPresheaf_obj,
    ObjectProperty.isLocal_eq_inverseImage_isomorphisms adj]

end Adjunction

section HasWeakSheafify

variable [HasWeakSheafify J A]

lemma W_toSheafify (P : Cᵒᵖ ⥤ A) : J.W (toSheafify J P) :=
#print axioms W_toSheafify
  J.W_adj_unit_app (sheafificationAdjunction J A) P

lemma W_iff {P₁ P₂ : Cᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) :
#print axioms W_iff
    J.W f ↔ IsIso ((presheafToSheaf J A).map f) :=
  J.W_iff_isIso_map_of_adjunction (sheafificationAdjunction J A) f

variable (A) in
lemma W_eq_inverseImage_isomorphisms :
#print axioms W_eq_inverseImage_isomorphisms
    J.W = (MorphismProperty.isomorphisms _).inverseImage (presheafToSheaf J A) :=
  J.W_eq_inverseImage_isomorphisms_of_adjunction (sheafificationAdjunction J A)

instance : (presheafToSheaf J A).IsLocalization J.W := by
  rw [W_eq_inverseImage_isomorphisms]
  exact (sheafificationAdjunction J A).isLocalization

end HasWeakSheafify

end GrothendieckTopology

end CategoryTheory

#print axioms W_eq_isLocal_range_sheafToPresheaf_obj
#print axioms W_sheafToPresheaf_map_iff_isIso
#print axioms W_adj_unit_app
#print axioms W_iff_isIso_map_of_adjunction
#print axioms W_eq_inverseImage_isomorphisms_of_adjunction
#print axioms W_toSheafify
#print axioms W_iff
#print axioms W_eq_inverseImage_isomorphisms

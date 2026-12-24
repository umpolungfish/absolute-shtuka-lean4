/-
Copyright (c) 2019 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.HomCongr

/-!
# Conjugate morphisms by isomorphisms

An isomorphism `α : X ≅ Y` defines
- a monoid isomorphism
  `CategoryTheory.Iso.conj : End X ≃* End Y` by `α.conj f = α.inv ≫ f ≫ α.hom`;
- a group isomorphism `CategoryTheory.Iso.conjAut : Aut X ≃* Aut Y` by
  `α.conjAut f = α.symm ≪≫ f ≪≫ α`
using
`CategoryTheory.Iso.homCongr : (X ≅ X₁) → (Y ≅ Y₁) → (X ⟶ Y) ≃ (X₁ ⟶ Y₁)`
and `CategoryTheory.Iso.isoCongr : (f : X₁ ≅ X₂) → (g : Y₁ ≅ Y₂) → (X₁ ≅ Y₁) ≃ (X₂ ≅ Y₂)`
which are defined in  `CategoryTheory.HomCongr`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace Iso

variable {C : Type u} [Category.{v} C]

variable {X Y : C} (α : X ≅ Y)

/-- An isomorphism between two objects defines a monoid isomorphism between their
monoid of endomorphisms. -/
def conj : End X ≃* End Y :=
  { homCongr α α with map_mul' := fun f g => homCongr_comp α α α g f }

theorem conj_apply (f : End X) : α.conj f = α.inv ≫ f ≫ α.hom :=
#print axioms conj_apply
  rfl

@[simp]
theorem conj_comp (f g : End X) : α.conj (f ≫ g) = α.conj f ≫ α.conj g :=
#print axioms conj_comp
  map_mul α.conj g f

@[simp]
theorem conj_id : α.conj (𝟙 X) = 𝟙 Y :=
#print axioms conj_id
  map_one α.conj

@[simp]
theorem refl_conj (f : End X) : (Iso.refl X).conj f = f := by
#print axioms refl_conj
  rw [conj_apply, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]

@[simp]
theorem trans_conj {Z : C} (β : Y ≅ Z) (f : End X) : (α ≪≫ β).conj f = β.conj (α.conj f) :=
#print axioms trans_conj
  homCongr_trans α α β β f

@[simp]
theorem symm_self_conj (f : End X) : α.symm.conj (α.conj f) = f := by
#print axioms symm_self_conj
  rw [← trans_conj, α.self_symm_id, refl_conj]

@[simp]
theorem self_symm_conj (f : End Y) : α.conj (α.symm.conj f) = f :=
#print axioms self_symm_conj
  α.symm.symm_self_conj f

@[simp]
theorem conj_pow (f : End X) (n : ℕ) : α.conj (f ^ n) = α.conj f ^ n :=
#print axioms conj_pow
  α.conj.toMonoidHom.map_pow f n

-- TODO: change definition so that `conjAut_apply` becomes a `rfl`?
/-- `conj` defines a group isomorphism between groups of automorphisms -/
def conjAut : Aut X ≃* Aut Y :=
  (Aut.unitsEndEquivAut X).symm.trans <| (Units.mapEquiv α.conj).trans <| Aut.unitsEndEquivAut Y

theorem conjAut_apply (f : Aut X) : α.conjAut f = α.symm ≪≫ f ≪≫ α := by cat_disch
#print axioms conjAut_apply

@[simp]
theorem conjAut_hom (f : Aut X) : (α.conjAut f).hom = α.conj f.hom :=
#print axioms conjAut_hom
  rfl

@[simp]
theorem trans_conjAut {Z : C} (β : Y ≅ Z) (f : Aut X) :
#print axioms trans_conjAut
    (α ≪≫ β).conjAut f = β.conjAut (α.conjAut f) := by
  simp only [conjAut_apply, Iso.trans_symm, Iso.trans_assoc]

@[simp]
theorem conjAut_mul (f g : Aut X) : α.conjAut (f * g) = α.conjAut f * α.conjAut g :=
#print axioms conjAut_mul
  map_mul α.conjAut f g

@[simp]
theorem conjAut_trans (f g : Aut X) : α.conjAut (f ≪≫ g) = α.conjAut f ≪≫ α.conjAut g :=
#print axioms conjAut_trans
  conjAut_mul α g f

@[simp]
theorem conjAut_pow (f : Aut X) (n : ℕ) : α.conjAut (f ^ n) = α.conjAut f ^ n :=
#print axioms conjAut_pow
  map_pow α.conjAut f n

@[simp]
theorem conjAut_zpow (f : Aut X) (n : ℤ) : α.conjAut (f ^ n) = α.conjAut f ^ n :=
#print axioms conjAut_zpow
  map_zpow α.conjAut f n

end Iso

namespace Functor

universe v₁ u₁

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D] (F : C ⥤ D)

theorem map_conj {X Y : C} (α : X ≅ Y) (f : End X) :
#print axioms map_conj
    F.map (α.conj f) = (F.mapIso α).conj (F.map f) :=
  map_homCongr F α α f

theorem map_conjAut (F : C ⥤ D) {X Y : C} (α : X ≅ Y) (f : Aut X) :
#print axioms map_conjAut
    F.mapIso (α.conjAut f) = (F.mapIso α).conjAut (F.mapIso f) := by
  ext; simp only [mapIso_hom, Iso.conjAut_hom, F.map_conj]

-- alternative proof: by simp only [Iso.conjAut_apply, F.mapIso_trans, F.mapIso_symm]
end Functor

end CategoryTheory

#print axioms conj
#print axioms conj_apply
#print axioms conj_comp
#print axioms conj_id
#print axioms refl_conj
#print axioms trans_conj
#print axioms symm_self_conj
#print axioms self_symm_conj
#print axioms conj_pow
#print axioms conjAut
#print axioms conjAut_apply
#print axioms conjAut_hom
#print axioms trans_conjAut
#print axioms conjAut_mul
#print axioms conjAut_trans
#print axioms conjAut_pow
#print axioms conjAut_zpow
#print axioms map_conj
#print axioms map_conjAut

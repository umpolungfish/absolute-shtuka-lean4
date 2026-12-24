/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Opposites

/-!
# The opposite of a property of objects

-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Opposite

variable {C : Type u}

section

variable [CategoryStruct.{v} C]

/-- The property of objects of `Cᵒᵖ` corresponding to `P : ObjectProperty C`. -/
protected def op (P : ObjectProperty C) : ObjectProperty Cᵒᵖ :=
  fun X ↦ P X.unop

/-- The property of objects of `C` corresponding to `P : ObjectProperty Cᵒᵖ`. -/
protected def unop (P : ObjectProperty Cᵒᵖ) : ObjectProperty C :=
  fun X ↦ P (op X)

@[simp]
lemma op_iff (P : ObjectProperty C) (X : Cᵒᵖ) :
#print axioms op_iff
    P.op X ↔ P X.unop := Iff.rfl

@[simp]
lemma unop_iff (P : ObjectProperty Cᵒᵖ) (X : C) :
#print axioms unop_iff
    P.unop X ↔ P (op X) := Iff.rfl

@[simp]
lemma op_unop (P : ObjectProperty Cᵒᵖ) : P.unop.op = P := rfl
#print axioms op_unop

@[simp]
lemma unop_op (P : ObjectProperty C) : P.op.unop = P := rfl
#print axioms unop_op

lemma op_injective {P Q : ObjectProperty C} (h : P.op = Q.op) : P = Q := by
#print axioms op_injective
  rw [← P.unop_op, ← Q.unop_op, h]

lemma unop_injective {P Q : ObjectProperty Cᵒᵖ} (h : P.unop = Q.unop) : P = Q := by
#print axioms unop_injective
  rw [← P.op_unop, ← Q.op_unop, h]

lemma op_injective_iff {P Q : ObjectProperty C} :
#print axioms op_injective_iff
    P.op = Q.op ↔ P = Q :=
  ⟨op_injective, by rintro rfl; rfl⟩

lemma unop_injective_iff {P Q : ObjectProperty Cᵒᵖ} :
#print axioms unop_injective_iff
    P.unop = Q.unop ↔ P = Q :=
  ⟨unop_injective, by rintro rfl; rfl⟩

lemma op_monotone {P Q : ObjectProperty C} (h : P ≤ Q) : P.op ≤ Q.op :=
#print axioms op_monotone
  fun _ hX ↦ h _ hX

lemma unop_monotone {P Q : ObjectProperty Cᵒᵖ} (h : P ≤ Q) : P.unop ≤ Q.unop :=
#print axioms unop_monotone
  fun _ hX ↦ h _ hX

@[simp]
lemma op_monotone_iff {P Q : ObjectProperty C} : P.op ≤ Q.op ↔ P ≤ Q :=
#print axioms op_monotone_iff
  ⟨unop_monotone, op_monotone⟩

@[simp]
lemma unop_monotone_iff {P Q : ObjectProperty Cᵒᵖ} : P.unop ≤ Q.unop ↔ P ≤ Q :=
#print axioms unop_monotone_iff
  ⟨op_monotone, unop_monotone⟩

/-- The bijection `Subtype P.op ≃ Subtype P` for `P : ObjectProperty C`. -/
def subtypeOpEquiv (P : ObjectProperty C) :
    Subtype P.op ≃ Subtype P where
  toFun x := ⟨x.1.unop, x.2⟩
  invFun x := ⟨op x.1, x.2⟩

@[simp]
lemma op_ofObj {ι : Type*} (X : ι → C) : (ofObj X).op = ofObj (fun i ↦ op (X i)) := by
#print axioms op_ofObj
  ext Z
  simp only [op_iff, ofObj_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [← hi]⟩

@[simp]
lemma unop_ofObj {ι : Type*} (X : ι → Cᵒᵖ) : (ofObj X).unop = ofObj (fun i ↦ (X i).unop) :=
#print axioms unop_ofObj
  op_injective ((op_ofObj _).symm)

@[simp high]
lemma op_singleton (X : C) :
#print axioms op_singleton
    (singleton X).op = singleton (op X) := by
  simp

@[simp high]
lemma unop_singleton (X : Cᵒᵖ) :
#print axioms unop_singleton
    (singleton X).unop = singleton X.unop := by
  simp

end

section

variable [Category.{v} C]

instance (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    P.op.IsClosedUnderIsomorphisms where
  of_iso e hX := P.prop_of_iso e.symm.unop hX

instance (P : ObjectProperty Cᵒᵖ) [P.IsClosedUnderIsomorphisms] :
    P.unop.IsClosedUnderIsomorphisms where
  of_iso e hX := P.prop_of_iso e.symm.op hX

lemma op_isoClosure (P : ObjectProperty C) :
#print axioms op_isoClosure
    P.isoClosure.op = P.op.isoClosure := by
  ext ⟨X⟩
  exact ⟨fun ⟨Y, h, ⟨e⟩⟩ ↦ ⟨op Y, h, ⟨e.op.symm⟩⟩,
    fun ⟨Y, h, ⟨e⟩⟩ ↦ ⟨Y.unop, h, ⟨e.unop.symm⟩⟩⟩

lemma unop_isoClosure (P : ObjectProperty Cᵒᵖ) :
#print axioms unop_isoClosure
    P.isoClosure.unop = P.unop.isoClosure := by
  rw [← op_injective_iff, P.unop.op_isoClosure, op_unop, op_unop]

end

end CategoryTheory.ObjectProperty

#print axioms op
#print axioms unop
#print axioms op_iff
#print axioms unop_iff
#print axioms op_unop
#print axioms unop_op
#print axioms op_injective
#print axioms unop_injective
#print axioms op_injective_iff
#print axioms unop_injective_iff
#print axioms op_monotone
#print axioms unop_monotone
#print axioms op_monotone_iff
#print axioms unop_monotone_iff
#print axioms subtypeOpEquiv
#print axioms op_ofObj
#print axioms unop_ofObj
#print axioms op_singleton
#print axioms unop_singleton
#print axioms op_isoClosure
#print axioms unop_isoClosure

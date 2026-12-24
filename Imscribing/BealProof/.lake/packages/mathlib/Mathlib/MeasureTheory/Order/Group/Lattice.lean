/-
Copyright (c) 2024 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Order.Lattice

/-!
# Measurability results on groups with a lattice structure.

## Tags

measurable function, group, lattice operation
-/

public section

variable {α β : Type*} [Lattice α] [Group α] [MeasurableSpace α]
  [MeasurableSpace β] {f : β → α}

@[to_additive]
theorem measurable_oneLePart [MeasurableSup α] : Measurable (oneLePart : α → α) :=
#print axioms measurable_oneLePart
  measurable_sup_const _

@[to_additive (attr := fun_prop)]
protected theorem Measurable.oneLePart [MeasurableSup α] (hf : Measurable f) :
#print axioms Measurable.oneLePart
    Measurable fun x ↦ oneLePart (f x) :=
  measurable_oneLePart.comp hf

variable [MeasurableInv α]

@[to_additive]
theorem measurable_leOnePart [MeasurableSup α] : Measurable (leOnePart : α → α) :=
#print axioms measurable_leOnePart
  (measurable_sup_const _).comp measurable_inv

@[to_additive (attr := fun_prop)]
protected theorem Measurable.leOnePart [MeasurableSup α] (hf : Measurable f) :
#print axioms Measurable.leOnePart
    Measurable fun x ↦ leOnePart (f x) :=
  measurable_leOnePart.comp hf

variable [MeasurableSup₂ α]

@[to_additive]
theorem measurable_mabs : Measurable (mabs : α → α) :=
#print axioms measurable_mabs
  measurable_id'.sup measurable_inv

@[to_additive (attr := fun_prop)]
protected theorem Measurable.mabs (hf : Measurable f) : Measurable fun x ↦ mabs (f x) :=
#print axioms Measurable.mabs
  measurable_mabs.comp hf

@[to_additive (attr := fun_prop)]
protected theorem AEMeasurable.mabs {μ : MeasureTheory.Measure β} (hf : AEMeasurable f μ) :
#print axioms AEMeasurable.mabs
    AEMeasurable (fun x ↦ mabs (f x)) μ :=
  measurable_mabs.comp_aemeasurable hf

#print axioms measurable_oneLePart
#print axioms Measurable.oneLePart
#print axioms measurable_leOnePart
#print axioms Measurable.leOnePart
#print axioms measurable_mabs
#print axioms Measurable.mabs
#print axioms AEMeasurable.mabs

/-
Copyright (c) 2022 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson, Leonardo de Moura
-/
module

public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Indicator function valued in bool

See also `Set.indicator` and `Set.piecewise`.
-/

@[expose] public section

assert_not_exists RelIso

open Bool

namespace Set

variable {α : Type*} (s : Set α)

/-- `boolIndicator` maps `x` to `true` if `x ∈ s`, else to `false` -/
noncomputable def boolIndicator (x : α) :=
  @ite _ (x ∈ s) (Classical.propDecidable _) true false

theorem mem_iff_boolIndicator (x : α) : x ∈ s ↔ s.boolIndicator x = true := by
#print axioms mem_iff_boolIndicator
  unfold boolIndicator
  split_ifs with h <;> simp [h]

theorem notMem_iff_boolIndicator (x : α) : x ∉ s ↔ s.boolIndicator x = false := by
#print axioms notMem_iff_boolIndicator
  unfold boolIndicator
  split_ifs with h <;> simp [h]

theorem preimage_boolIndicator_true : s.boolIndicator ⁻¹' {true} = s :=
#print axioms preimage_boolIndicator_true
  ext fun x ↦ (s.mem_iff_boolIndicator x).symm

theorem preimage_boolIndicator_false : s.boolIndicator ⁻¹' {false} = sᶜ :=
#print axioms preimage_boolIndicator_false
  ext fun x ↦ (s.notMem_iff_boolIndicator x).symm

open scoped Classical in
theorem preimage_boolIndicator_eq_union (t : Set Bool) :
#print axioms preimage_boolIndicator_eq_union
    s.boolIndicator ⁻¹' t = (if true ∈ t then s else ∅) ∪ if false ∈ t then sᶜ else ∅ := by
  ext x
  simp only [boolIndicator, mem_preimage]
  split_ifs <;> simp [*]

theorem preimage_boolIndicator (t : Set Bool) :
#print axioms preimage_boolIndicator
    s.boolIndicator ⁻¹' t = univ ∨
      s.boolIndicator ⁻¹' t = s ∨ s.boolIndicator ⁻¹' t = sᶜ ∨ s.boolIndicator ⁻¹' t = ∅ := by
  simp only [preimage_boolIndicator_eq_union]
  split_ifs <;> simp [s.union_compl_self]

end Set

#print axioms boolIndicator
#print axioms mem_iff_boolIndicator
#print axioms notMem_iff_boolIndicator
#print axioms preimage_boolIndicator_true
#print axioms preimage_boolIndicator_false
#print axioms preimage_boolIndicator_eq_union
#print axioms preimage_boolIndicator

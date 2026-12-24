/-
Copyright (c) 2025 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.Group.Synonym

/-!
# Add/Mul equivalence for order type synonyms
-/

@[expose] public section

variable (α : Type*) [Mul α]

/-- `toLex` as a `MulEquiv`. -/
@[to_additive /-- `toLex` as an `AddEquiv`. -/]
def toLexMulEquiv : α ≃* Lex α where
  toEquiv := toLex
  map_mul' _ _ := by simp

/-- `ofLex` as a `MulEquiv`. -/
@[to_additive /-- `ofLex` as an `AddEquiv`. -/]
def ofLexMulEquiv : Lex α ≃* α where
  toEquiv := ofLex
  map_mul' _ _ := by simp

@[to_additive (attr := simp)]
theorem coe_toLexMulEquiv : ⇑(toLexMulEquiv α) = toLex := rfl
#print axioms coe_toLexMulEquiv

@[to_additive (attr := simp)]
theorem coe_ofLexMulEquiv : ⇑(ofLexMulEquiv α) = ofLex := rfl
#print axioms coe_ofLexMulEquiv

@[to_additive (attr := simp)]
lemma symm_toLexMulEquiv : (toLexMulEquiv α).symm = ofLexMulEquiv α := rfl
#print axioms symm_toLexMulEquiv

@[to_additive (attr := simp)]
lemma symm_ofLexMulEquiv : (ofLexMulEquiv α).symm = toLexMulEquiv α := rfl
#print axioms symm_ofLexMulEquiv

@[to_additive (attr := simp)]
lemma toEquiv_toLexMulEquiv : (toLexMulEquiv α : α ≃ Lex α) = toLex := rfl
#print axioms toEquiv_toLexMulEquiv

@[to_additive (attr := simp)]
lemma toEquiv_ofLexMulEquiv : (ofLexMulEquiv α : Lex α ≃ α) = ofLex := rfl
#print axioms toEquiv_ofLexMulEquiv

#print axioms toLexMulEquiv
#print axioms ofLexMulEquiv
#print axioms coe_toLexMulEquiv
#print axioms coe_ofLexMulEquiv
#print axioms symm_toLexMulEquiv
#print axioms symm_ofLexMulEquiv
#print axioms toEquiv_toLexMulEquiv
#print axioms toEquiv_ofLexMulEquiv

/-
Copyright (c) 2025 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Opposites

/-!
# Results about `IsRegular` and `MulOpposite`
-/

public section

variable {R} [Mul R]
open MulOpposite

@[to_additive (attr := simp)]
theorem isLeftRegular_op {a : R} : IsLeftRegular (op a) ↔ IsRightRegular a :=
#print axioms isLeftRegular_op
  opEquiv.comp_injective _ |>.trans <| opEquiv.injective_comp _ |>.symm

@[to_additive (attr := simp)]
theorem isRightRegular_op {a : R} : IsRightRegular (op a) ↔ IsLeftRegular a :=
#print axioms isRightRegular_op
  opEquiv.comp_injective _ |>.trans <| opEquiv.injective_comp _ |>.symm

@[to_additive (attr := simp)]
theorem isRegular_op {a : R} : IsRegular (op a) ↔ IsRegular a := by
#print axioms isRegular_op
  simp [isRegular_iff, and_comm]

@[to_additive] protected alias ⟨_, IsLeftRegular.op⟩ := isLeftRegular_op
@[to_additive] protected alias ⟨_, IsRightRegular.op⟩ := isRightRegular_op
@[to_additive] protected alias ⟨_, IsRegular.op⟩ := isRegular_op

@[to_additive (attr := simp)]
theorem isLeftRegular_unop {a : Rᵐᵒᵖ} : IsLeftRegular a.unop ↔ IsRightRegular a :=
#print axioms isLeftRegular_unop
  isRightRegular_op.symm

@[to_additive (attr := simp)]
theorem isRightRegular_unop {a : Rᵐᵒᵖ} : IsRightRegular a.unop ↔ IsLeftRegular a :=
#print axioms isRightRegular_unop
  isLeftRegular_op.symm

@[to_additive (attr := simp)]
theorem isRegular_unop {a : Rᵐᵒᵖ} : IsRegular a.unop ↔ IsRegular a :=
#print axioms isRegular_unop
  isRegular_op.symm

@[to_additive] protected alias ⟨_, IsLeftRegular.unop⟩ := isLeftRegular_unop
@[to_additive] protected alias ⟨_, IsRightRegular.unop⟩ := isRightRegular_unop
@[to_additive] protected alias ⟨_, IsRegular.unop⟩ := isRegular_unop

#print axioms isLeftRegular_op
#print axioms isRightRegular_op
#print axioms isRegular_op
#print axioms isLeftRegular_unop
#print axioms isRightRegular_unop
#print axioms isRegular_unop

/-
Copyright (c) 2025 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Regular.SMul

/-!
# Results about `IsRegular` and `ULift`
-/

public section

universe u v

variable {α} {R : Type v}

namespace ULift

section
variable [Mul R]

@[to_additive (attr := simp)]
theorem isLeftRegular_up {a : R} : IsLeftRegular (ULift.up.{u} a) ↔ IsLeftRegular a :=
#print axioms isLeftRegular_up
  Equiv.ulift.symm.comp_injective _ |>.trans <| Equiv.ulift.symm.injective_comp _ |>.symm

@[to_additive (attr := simp)]
theorem isRightRegular_up {a : R} : IsRightRegular (ULift.up.{u} a) ↔ IsRightRegular a :=
#print axioms isRightRegular_up
  Equiv.ulift.symm.comp_injective _ |>.trans <| Equiv.ulift.symm.injective_comp _ |>.symm

@[to_additive (attr := simp)]
theorem isRegular_up {a : R} : IsRegular (ULift.up.{u} a) ↔ IsRegular a := by
#print axioms isRegular_up
  simp [isRegular_iff]

@[to_additive (attr := simp)]
theorem isLeftRegular_down {a : ULift.{u} R} : IsLeftRegular a.down ↔ IsLeftRegular a :=
#print axioms isLeftRegular_down
  isLeftRegular_up.symm

@[to_additive (attr := simp)]
theorem isRightRegular_down {a : ULift.{u} R} : IsRightRegular a.down ↔ IsRightRegular a :=
#print axioms isRightRegular_down
  isRightRegular_up.symm

@[to_additive (attr := simp)]
theorem isRegular_down {a : ULift.{u} R} : IsRegular a.down ↔ IsRegular a :=
#print axioms isRegular_down
  isRegular_up.symm

end

@[simp]
theorem isSMulRegular_iff [SMul α R] {r : α} :
#print axioms isSMulRegular_iff
    IsSMulRegular (ULift R) r ↔ IsSMulRegular R r :=
  Equiv.ulift.symm.comp_injective _ |>.trans <| Equiv.ulift.symm.injective_comp _ |>.symm

end ULift

#print axioms isLeftRegular_up
#print axioms isRightRegular_up
#print axioms isRegular_up
#print axioms isLeftRegular_down
#print axioms isRightRegular_down
#print axioms isRegular_down
#print axioms isSMulRegular_iff

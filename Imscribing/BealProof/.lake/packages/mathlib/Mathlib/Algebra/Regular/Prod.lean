/-
Copyright (c) 2025 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Regular.SMul

/-!
# Results about `IsRegular` and `Prod`
-/

public section

variable {α R S : Type*}

section
variable [Mul R] [Mul S]

@[to_additive (attr := simp)]
theorem Prod.isLeftRegular_mk {a : R} {b : S} :
#print axioms Prod.isLeftRegular_mk
    IsLeftRegular (a, b) ↔ IsLeftRegular a ∧ IsLeftRegular b :=
  have : Nonempty R := ⟨a⟩; have : Nonempty S := ⟨b⟩; Prod.map_injective

@[to_additive (attr := simp)]
theorem Prod.isRightRegular_mk {a : R} {b : S} :
#print axioms Prod.isRightRegular_mk
    IsRightRegular (a, b) ↔ IsRightRegular a ∧ IsRightRegular b :=
  have : Nonempty R := ⟨a⟩; have : Nonempty S := ⟨b⟩; Iff.symm <| Prod.map_injective |>.symm

@[to_additive (attr := simp)]
theorem Prod.isRegular_mk {a : R} {b : S} : IsRegular (a, b) ↔ IsRegular a ∧ IsRegular b := by
#print axioms Prod.isRegular_mk
  simp [isRegular_iff, and_and_and_comm]

@[to_additive]
theorem IsLeftRegular.prodMk {a : R} {b : S} (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
#print axioms IsLeftRegular.prodMk
    IsLeftRegular (a, b) := Prod.isLeftRegular_mk.2 ⟨ha, hb⟩

@[to_additive]
theorem IsRightRegular.prodMk {a : R} {b : S} (ha : IsRightRegular a) (hb : IsRightRegular b) :
#print axioms IsRightRegular.prodMk
    IsRightRegular (a, b) := Prod.isRightRegular_mk.2 ⟨ha, hb⟩

@[to_additive]
theorem IsRegular.prodMk {a : R} {b : S} (ha : IsRegular a) (hb : IsRegular b) :
#print axioms IsRegular.prodMk
    IsRegular (a, b) := Prod.isRegular_mk.2 ⟨ha, hb⟩

end

@[simp]
theorem Prod.isSMulRegular_iff [SMul α R] [SMul α S] {r : α} [Nonempty R] [Nonempty S] :
#print axioms Prod.isSMulRegular_iff
    IsSMulRegular (R × S) r ↔ IsSMulRegular R r ∧ IsSMulRegular S r :=
  Prod.map_injective

#print axioms Prod.isLeftRegular_mk
#print axioms Prod.isRightRegular_mk
#print axioms Prod.isRegular_mk
#print axioms IsLeftRegular.prodMk
#print axioms IsRightRegular.prodMk
#print axioms IsRegular.prodMk
#print axioms Prod.isSMulRegular_iff

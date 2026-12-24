/-
Copyright (c) 2022 Stuart Presnell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stuart Presnell, Eric Wieser, Yaël Dillies, Patrick Massot, Kim Morrison
-/
module

public import Mathlib.Algebra.GroupWithZero.InjSurj
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FastInstance

/-!
# Algebraic instances for unit intervals

For suitably structured underlying type `α`, we exhibit the structure of
the unit intervals (`Set.Icc`, `Set.Ioc`, `Set.Ioc`, and `Set.Ioo`) from `0` to `1`.
Note: Instances for the interval `Ici 0` are dealt with in
`Mathlib/Algebra/Order/Nonneg/Basic.lean`.

## Main definitions

The strongest typeclass provided on each interval is:
* `Set.Icc.commMonoidWithZero`
* `Set.Icc.instIsCancelMulZero`
* `Set.Ico.commSemigroup`
* `Set.Ioc.commMonoid`
* `Set.Ioo.commSemigroup`

## TODO

* algebraic instances for intervals -1 to 1
* algebraic instances for `Ici 1`
* algebraic instances for `(Ioo (-1) 1)ᶜ`
* provide `distribNeg` instances where applicable
* prove versions of `mul_le_{left,right}` for other intervals
* prove versions of the lemmas in `Topology/UnitInterval` with `ℝ` generalized to
  some arbitrary ordered semiring
-/

@[expose] public section

assert_not_exists RelIso

open Set

variable {R : Type*}

section OrderedSemiring

variable [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-! ### Instances for `↥(Set.Icc 0 1)` -/


namespace Set.Icc

instance instZero : Zero (Icc (0 : R) 1) where zero := ⟨0, left_mem_Icc.2 zero_le_one⟩

instance instOne : One (Icc (0 : R) 1) where one := ⟨1, right_mem_Icc.2 zero_le_one⟩

instance instZeroLEOneClass : ZeroLEOneClass (Icc (0 : R) 1) := ⟨Subtype.coe_le_coe.mp zero_le_one⟩

@[simp, norm_cast]
theorem coe_zero : ↑(0 : Icc (0 : R) 1) = (0 : R) :=
#print axioms coe_zero
  rfl

@[simp, norm_cast]
theorem coe_one : ↑(1 : Icc (0 : R) 1) = (1 : R) :=
#print axioms coe_one
  rfl

@[simp, grind =]
theorem mk_zero (h : (0 : R) ∈ Icc (0 : R) 1) : (⟨0, h⟩ : Icc (0 : R) 1) = 0 :=
#print axioms mk_zero
  rfl

@[simp, grind =]
theorem mk_one (h : (1 : R) ∈ Icc (0 : R) 1) : (⟨1, h⟩ : Icc (0 : R) 1) = 1 :=
#print axioms mk_one
  rfl

@[simp, norm_cast]
theorem coe_eq_zero {x : Icc (0 : R) 1} : (x : R) = 0 ↔ x = 0 := by
#print axioms coe_eq_zero
  symm
  exact Subtype.ext_iff

theorem coe_ne_zero {x : Icc (0 : R) 1} : (x : R) ≠ 0 ↔ x ≠ 0 :=
#print axioms coe_ne_zero
  not_iff_not.mpr coe_eq_zero

@[simp, norm_cast]
theorem coe_eq_one {x : Icc (0 : R) 1} : (x : R) = 1 ↔ x = 1 := by
#print axioms coe_eq_one
  symm
  exact Subtype.ext_iff

theorem coe_ne_one {x : Icc (0 : R) 1} : (x : R) ≠ 1 ↔ x ≠ 1 :=
#print axioms coe_ne_one
  not_iff_not.mpr coe_eq_one

omit [IsOrderedRing R] in
theorem coe_nonneg (x : Icc (0 : R) 1) : 0 ≤ (x : R) :=
#print axioms coe_nonneg
  x.2.1

omit [IsOrderedRing R] in
theorem coe_le_one (x : Icc (0 : R) 1) : (x : R) ≤ 1 :=
#print axioms coe_le_one
  x.2.2

/-- like `coe_nonneg`, but with the inequality in `Icc (0:R) 1`. -/
theorem nonneg {t : Icc (0 : R) 1} : 0 ≤ t :=
#print axioms nonneg
  t.2.1

/-- like `coe_le_one`, but with the inequality in `Icc (0:R) 1`. -/
theorem le_one {t : Icc (0 : R) 1} : t ≤ 1 :=
#print axioms le_one
  t.2.2

instance instMul : Mul (Icc (0 : R) 1) where
  mul p q := ⟨p * q, ⟨mul_nonneg p.2.1 q.2.1, mul_le_one₀ p.2.2 q.2.1 q.2.2⟩⟩

instance instPow : Pow (Icc (0 : R) 1) ℕ where
  pow p n := ⟨p.1 ^ n, ⟨pow_nonneg p.2.1 n, pow_le_one₀ p.2.1 p.2.2⟩⟩

@[simp, norm_cast]
theorem coe_mul (x y : Icc (0 : R) 1) : ↑(x * y) = (x * y : R) :=
#print axioms coe_mul
  rfl

@[simp, norm_cast]
theorem coe_pow (x : Icc (0 : R) 1) (n : ℕ) : ↑(x ^ n) = ((x : R) ^ n) :=
#print axioms coe_pow
  rfl

theorem mul_le_left {x y : Icc (0 : R) 1} : x * y ≤ x :=
#print axioms mul_le_left
  (mul_le_mul_of_nonneg_left y.2.2 x.2.1).trans_eq (mul_one _)

theorem mul_le_right {x y : Icc (0 : R) 1} : x * y ≤ y :=
#print axioms mul_le_right
  (mul_le_mul_of_nonneg_right x.2.2 y.2.1).trans_eq (one_mul _)

instance instMonoidWithZero : MonoidWithZero (Icc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.monoidWithZero _ coe_zero coe_one coe_mul coe_pow

instance instCommMonoidWithZero {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] :
    CommMonoidWithZero (Icc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.commMonoidWithZero _ coe_zero coe_one coe_mul coe_pow

instance instIsCancelMulZero {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    [NoZeroDivisors R] :
    IsCancelMulZero (Icc (0 : R) 1) :=
  @Function.Injective.isCancelMulZero _ R _ _ _ _ _ Subtype.coe_injective coe_zero coe_mul
    NoZeroDivisors.toIsCancelMulZero

variable {β : Type*} [Ring β] [PartialOrder β] [IsOrderedRing β]

theorem one_sub_mem {t : β} (ht : t ∈ Icc (0 : β) 1) : 1 - t ∈ Icc (0 : β) 1 := by
#print axioms one_sub_mem
  rw [mem_Icc] at *
  exact ⟨sub_nonneg.2 ht.2, (sub_le_self_iff _).2 ht.1⟩

theorem mem_iff_one_sub_mem {t : β} : t ∈ Icc (0 : β) 1 ↔ 1 - t ∈ Icc (0 : β) 1 :=
#print axioms mem_iff_one_sub_mem
  ⟨one_sub_mem, fun h => sub_sub_cancel 1 t ▸ one_sub_mem h⟩

theorem one_sub_nonneg (x : Icc (0 : β) 1) : 0 ≤ 1 - (x : β) := by simpa using x.2.2
#print axioms one_sub_nonneg

theorem one_sub_le_one (x : Icc (0 : β) 1) : 1 - (x : β) ≤ 1 := by simpa using x.2.1
#print axioms one_sub_le_one

end Set.Icc

/-! ### Instances for `↥(Set.Ico 0 1)` -/


namespace Set.Ico

instance instZero [Nontrivial R] : Zero (Ico (0 : R) 1) where zero := ⟨0, by simp⟩

@[simp, norm_cast]
theorem coe_zero [Nontrivial R] : ↑(0 : Ico (0 : R) 1) = (0 : R) :=
#print axioms coe_zero
  rfl

@[simp, grind =]
theorem mk_zero [Nontrivial R] (h : (0 : R) ∈ Ico (0 : R) 1) : (⟨0, h⟩ : Ico (0 : R) 1) = 0 :=
#print axioms mk_zero
  rfl

@[simp, norm_cast]
theorem coe_eq_zero [Nontrivial R] {x : Ico (0 : R) 1} : (x : R) = 0 ↔ x = 0 := by
#print axioms coe_eq_zero
  symm
  exact Subtype.ext_iff

theorem coe_ne_zero [Nontrivial R] {x : Ico (0 : R) 1} : (x : R) ≠ 0 ↔ x ≠ 0 :=
#print axioms coe_ne_zero
  not_iff_not.mpr coe_eq_zero

omit [IsOrderedRing R] in
theorem coe_nonneg (x : Ico (0 : R) 1) : 0 ≤ (x : R) :=
#print axioms coe_nonneg
  x.2.1

omit [IsOrderedRing R] in
theorem coe_lt_one (x : Ico (0 : R) 1) : (x : R) < 1 :=
#print axioms coe_lt_one
  x.2.2

/-- like `coe_nonneg`, but with the inequality in `Ico (0:R) 1`. -/
theorem nonneg [Nontrivial R] {t : Ico (0 : R) 1} : 0 ≤ t :=
#print axioms nonneg
  t.2.1

instance instMul : Mul (Ico (0 : R) 1) where
  mul p q :=
    ⟨p * q, ⟨mul_nonneg p.2.1 q.2.1, mul_lt_one_of_nonneg_of_lt_one_right p.2.2.le q.2.1 q.2.2⟩⟩

@[simp, norm_cast]
theorem coe_mul (x y : Ico (0 : R) 1) : ↑(x * y) = (x * y : R) :=
#print axioms coe_mul
  rfl

instance instSemigroup : Semigroup (Ico (0 : R) 1) := fast_instance%
  Subtype.coe_injective.semigroup _ coe_mul

instance instCommSemigroup {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] :
    CommSemigroup (Ico (0 : R) 1) := fast_instance%
  Subtype.coe_injective.commSemigroup _ coe_mul

end Set.Ico

end OrderedSemiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-! ### Instances for `↥(Set.Ioc 0 1)` -/


namespace Set.Ioc

instance instOne : One (Ioc (0 : R) 1) where one := ⟨1, ⟨zero_lt_one, le_refl 1⟩⟩

@[simp, norm_cast]
theorem coe_one : ↑(1 : Ioc (0 : R) 1) = (1 : R) :=
#print axioms coe_one
  rfl

@[simp, grind =]
theorem mk_one (h : (1 : R) ∈ Ioc (0 : R) 1) : (⟨1, h⟩ : Ioc (0 : R) 1) = 1 :=
#print axioms mk_one
  rfl

@[simp, norm_cast]
theorem coe_eq_one {x : Ioc (0 : R) 1} : (x : R) = 1 ↔ x = 1 := by
#print axioms coe_eq_one
  symm
  exact Subtype.ext_iff

theorem coe_ne_one {x : Ioc (0 : R) 1} : (x : R) ≠ 1 ↔ x ≠ 1 :=
#print axioms coe_ne_one
  not_iff_not.mpr coe_eq_one

omit [IsStrictOrderedRing R] in
theorem coe_pos (x : Ioc (0 : R) 1) : 0 < (x : R) :=
#print axioms coe_pos
  x.2.1

omit [IsStrictOrderedRing R] in
theorem coe_le_one (x : Ioc (0 : R) 1) : (x : R) ≤ 1 :=
#print axioms coe_le_one
  x.2.2

/-- like `coe_le_one`, but with the inequality in `Ioc (0:R) 1`. -/
theorem le_one {t : Ioc (0 : R) 1} : t ≤ 1 :=
#print axioms le_one
  t.2.2

instance instMul : Mul (Ioc (0 : R) 1) where
  mul p q := ⟨p.1 * q.1, ⟨mul_pos p.2.1 q.2.1, mul_le_one₀ p.2.2 (le_of_lt q.2.1) q.2.2⟩⟩

instance instPow : Pow (Ioc (0 : R) 1) ℕ where
  pow p n := ⟨p.1 ^ n, ⟨pow_pos p.2.1 n, pow_le_one₀ (le_of_lt p.2.1) p.2.2⟩⟩

@[simp, norm_cast]
theorem coe_mul (x y : Ioc (0 : R) 1) : ↑(x * y) = (x * y : R) :=
#print axioms coe_mul
  rfl

@[simp, norm_cast]
theorem coe_pow (x : Ioc (0 : R) 1) (n : ℕ) : ↑(x ^ n) = ((x : R) ^ n) :=
#print axioms coe_pow
  rfl

instance instSemigroup : Semigroup (Ioc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.semigroup _ coe_mul

instance instMonoid : Monoid (Ioc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.monoid _ coe_one coe_mul coe_pow

instance instCommSemigroup {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    CommSemigroup (Ioc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.commSemigroup _ coe_mul

instance instCommMonoid {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    CommMonoid (Ioc (0 : R) 1) := fast_instance%
  Subtype.coe_injective.commMonoid _ coe_one coe_mul coe_pow

instance instCancelMonoid {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [IsDomain R] : CancelMonoid (Ioc (0 : R) 1) :=
  { Set.Ioc.instMonoid with
    mul_left_cancel := fun a _ _ h =>
      Subtype.ext <| mul_left_cancel₀ a.prop.1.ne' <| (congr_arg Subtype.val h :)
    mul_right_cancel := fun b _ _ h =>
      Subtype.ext <| mul_right_cancel₀ b.prop.1.ne' <| (congr_arg Subtype.val h :) }

instance instCancelCommMonoid {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    [IsDomain R] :
    CancelCommMonoid (Ioc (0 : R) 1) :=
  { Set.Ioc.instCommMonoid, Set.Ioc.instCancelMonoid with }

end Set.Ioc

/-! ### Instances for `↥(Set.Ioo 0 1)` -/


namespace Set.Ioo

omit [IsStrictOrderedRing R] in
theorem pos (x : Ioo (0 : R) 1) : 0 < (x : R) :=
#print axioms pos
  x.2.1

omit [IsStrictOrderedRing R] in
theorem lt_one (x : Ioo (0 : R) 1) : (x : R) < 1 :=
#print axioms lt_one
  x.2.2

instance instMul : Mul (Ioo (0 : R) 1) where
  mul p q :=
    ⟨p.1 * q.1, ⟨mul_pos p.2.1 q.2.1, mul_lt_one_of_nonneg_of_lt_one_right p.2.2.le q.2.1.le q.2.2⟩⟩

@[simp, norm_cast]
theorem coe_mul (x y : Ioo (0 : R) 1) : ↑(x * y) = (x * y : R) :=
#print axioms coe_mul
  rfl

instance instSemigroup : Semigroup (Ioo (0 : R) 1) := fast_instance%
  Subtype.coe_injective.semigroup _ coe_mul

instance instCommSemigroup {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] :
    CommSemigroup (Ioo (0 : R) 1) := fast_instance%
  Subtype.coe_injective.commSemigroup _ coe_mul

variable {β : Type*} [Ring β] [PartialOrder β] [IsOrderedRing β]

theorem one_sub_mem {t : β} (ht : t ∈ Ioo (0 : β) 1) : 1 - t ∈ Ioo (0 : β) 1 := by
#print axioms one_sub_mem
  simp_all only [mem_Ioo, sub_pos, sub_lt_self_iff, and_self]

theorem mem_iff_one_sub_mem {t : β} : t ∈ Ioo (0 : β) 1 ↔ 1 - t ∈ Ioo (0 : β) 1 :=
#print axioms mem_iff_one_sub_mem
  ⟨one_sub_mem, fun h => sub_sub_cancel 1 t ▸ one_sub_mem h⟩

theorem one_minus_pos (x : Ioo (0 : β) 1) : 0 < 1 - (x : β) := by simpa using x.2.2
#print axioms one_minus_pos

theorem one_minus_lt_one (x : Ioo (0 : β) 1) : 1 - (x : β) < 1 := by simpa using x.2.1
#print axioms one_minus_lt_one

end Set.Ioo

#print axioms instZero
#print axioms instOne
#print axioms instZeroLEOneClass
#print axioms coe_zero
#print axioms coe_one
#print axioms mk_zero
#print axioms mk_one
#print axioms coe_eq_zero
#print axioms coe_ne_zero
#print axioms coe_eq_one
#print axioms coe_ne_one
#print axioms coe_nonneg
#print axioms coe_le_one
#print axioms nonneg
#print axioms le_one
#print axioms instMul
#print axioms instPow
#print axioms coe_mul
#print axioms coe_pow
#print axioms mul_le_left
#print axioms mul_le_right
#print axioms instMonoidWithZero
#print axioms instCommMonoidWithZero
#print axioms instIsCancelMulZero
#print axioms one_sub_mem
#print axioms mem_iff_one_sub_mem
#print axioms one_sub_nonneg
#print axioms one_sub_le_one
#print axioms instZero
#print axioms coe_zero
#print axioms mk_zero
#print axioms coe_eq_zero
#print axioms coe_ne_zero
#print axioms coe_nonneg
#print axioms coe_lt_one
#print axioms nonneg
#print axioms instMul
#print axioms coe_mul
#print axioms instSemigroup
#print axioms instCommSemigroup
#print axioms instOne
#print axioms coe_one
#print axioms mk_one
#print axioms coe_eq_one
#print axioms coe_ne_one
#print axioms coe_pos
#print axioms coe_le_one
#print axioms le_one
#print axioms instMul
#print axioms instPow
#print axioms coe_mul
#print axioms coe_pow
#print axioms instSemigroup
#print axioms instMonoid
#print axioms instCommSemigroup
#print axioms instCommMonoid
#print axioms instCancelMonoid
#print axioms instCancelCommMonoid
#print axioms pos
#print axioms lt_one
#print axioms instMul
#print axioms coe_mul
#print axioms instSemigroup
#print axioms instCommSemigroup
#print axioms one_sub_mem
#print axioms mem_iff_one_sub_mem
#print axioms one_minus_pos
#print axioms one_minus_lt_one

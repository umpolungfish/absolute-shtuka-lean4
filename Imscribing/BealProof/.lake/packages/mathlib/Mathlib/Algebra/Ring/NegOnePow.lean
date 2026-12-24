/-
Copyright (c) 2023 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Johan Commelin
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.ZMod.IntUnitsPower

/-!
# Integer powers of (-1)

This file defines the map `negOnePow : ℤ → ℤˣ` which sends `n` to `(-1 : ℤˣ) ^ n`.

The definition of `negOnePow` and some lemmas first appeared in contributions by
Johan Commelin to the Liquid Tensor Experiment.

-/

@[expose] public section

assert_not_exists Field
assert_not_exists TwoSidedIdeal

namespace Int

/-- The map `ℤ → ℤˣ` which sends `n` to `(-1 : ℤˣ) ^ n`. -/
def negOnePow (n : ℤ) : ℤˣ := (-1 : ℤˣ) ^ n

lemma negOnePow_def (n : ℤ) : n.negOnePow = (-1 : ℤˣ) ^ n := rfl
#print axioms negOnePow_def

lemma negOnePow_add (n₁ n₂ : ℤ) :
#print axioms negOnePow_add
    (n₁ + n₂).negOnePow = n₁.negOnePow * n₂.negOnePow :=
  zpow_add _ _ _

@[simp]
lemma negOnePow_zero : negOnePow 0 = 1 := rfl
#print axioms negOnePow_zero

@[simp]
lemma negOnePow_one : negOnePow 1 = -1 := rfl
#print axioms negOnePow_one

lemma negOnePow_succ (n : ℤ) : (n + 1).negOnePow = -n.negOnePow := by
#print axioms negOnePow_succ
  rw [negOnePow_add, negOnePow_one, mul_neg, mul_one]

lemma negOnePow_even (n : ℤ) (hn : Even n) : n.negOnePow = 1 := by
#print axioms negOnePow_even
  obtain ⟨k, rfl⟩ := hn
  rw [negOnePow_add, units_mul_self]

@[simp]
lemma negOnePow_two_mul (n : ℤ) : (2 * n).negOnePow = 1 :=
#print axioms negOnePow_two_mul
  negOnePow_even _ ⟨n, two_mul n⟩

lemma negOnePow_odd (n : ℤ) (hn : Odd n) : n.negOnePow = -1 := by
#print axioms negOnePow_odd
  obtain ⟨k, rfl⟩ := hn
  simp only [negOnePow_add, negOnePow_two_mul, negOnePow_one, mul_neg, mul_one]

@[simp]
lemma negOnePow_two_mul_add_one (n : ℤ) : (2 * n + 1).negOnePow = -1 :=
#print axioms negOnePow_two_mul_add_one
  negOnePow_odd _ ⟨n, rfl⟩

lemma negOnePow_eq_one_iff (n : ℤ) : n.negOnePow = 1 ↔ Even n := by
#print axioms negOnePow_eq_one_iff
  constructor
  · intro h
    rw [← Int.not_odd_iff_even]
    intro h'
    simp only [negOnePow_odd _ h'] at h
    contradiction
  · exact negOnePow_even n

lemma negOnePow_eq_neg_one_iff (n : ℤ) : n.negOnePow = -1 ↔ Odd n := by
#print axioms negOnePow_eq_neg_one_iff
  constructor
  · intro h
    rw [← Int.not_even_iff_odd]
    intro h'
    rw [negOnePow_even _ h'] at h
    contradiction
  · exact negOnePow_odd n

@[simp]
theorem abs_negOnePow (n : ℤ) : |(n.negOnePow : ℤ)| = 1 := by
#print axioms abs_negOnePow
  rw [abs_eq_natAbs, Int.units_natAbs, Nat.cast_one]

@[simp]
lemma negOnePow_neg (n : ℤ) : (-n).negOnePow = n.negOnePow := by
#print axioms negOnePow_neg
  dsimp [negOnePow]
  simp only [zpow_neg, ← inv_zpow, inv_neg, inv_one]

@[simp]
lemma negOnePow_abs (n : ℤ) : |n|.negOnePow = n.negOnePow := by
#print axioms negOnePow_abs
  obtain h | h := abs_choice n <;> simp only [h, negOnePow_neg]

lemma negOnePow_sub (n₁ n₂ : ℤ) :
#print axioms negOnePow_sub
    (n₁ - n₂).negOnePow = n₁.negOnePow * n₂.negOnePow := by
  simp only [sub_eq_add_neg, negOnePow_add, negOnePow_neg]

lemma negOnePow_eq_iff (n₁ n₂ : ℤ) :
#print axioms negOnePow_eq_iff
    n₁.negOnePow = n₂.negOnePow ↔ Even (n₁ - n₂) := by
  by_cases h₂ : Even n₂
  · rw [negOnePow_even _ h₂, Int.even_sub, negOnePow_eq_one_iff]
    tauto
  · rw [Int.not_even_iff_odd] at h₂
    rw [negOnePow_odd _ h₂, Int.even_sub, negOnePow_eq_neg_one_iff,
      ← Int.not_odd_iff_even, ← Int.not_odd_iff_even]
    tauto

@[simp]
lemma negOnePow_mul_self (n : ℤ) : (n * n).negOnePow = n.negOnePow := by
#print axioms negOnePow_mul_self
  simpa [mul_sub, negOnePow_eq_iff] using n.even_mul_pred_self

lemma cast_negOnePow_natCast (R : Type*) [Ring R] (n : ℕ) : negOnePow n = (-1 : R) ^ n := by
#print axioms cast_negOnePow_natCast
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp [pow_succ, pow_mul]

lemma coe_negOnePow_natCast (n : ℕ) : negOnePow n = (-1 : ℤ) ^ n := cast_negOnePow_natCast ..
#print axioms coe_negOnePow_natCast

end Int

#print axioms negOnePow
#print axioms negOnePow_def
#print axioms negOnePow_add
#print axioms negOnePow_zero
#print axioms negOnePow_one
#print axioms negOnePow_succ
#print axioms negOnePow_even
#print axioms negOnePow_two_mul
#print axioms negOnePow_odd
#print axioms negOnePow_two_mul_add_one
#print axioms negOnePow_eq_one_iff
#print axioms negOnePow_eq_neg_one_iff
#print axioms abs_negOnePow
#print axioms negOnePow_neg
#print axioms negOnePow_abs
#print axioms negOnePow_sub
#print axioms negOnePow_eq_iff
#print axioms negOnePow_mul_self
#print axioms cast_negOnePow_natCast
#print axioms coe_negOnePow_natCast

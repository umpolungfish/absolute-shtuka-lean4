/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Gabriel Ebner
-/
module

public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Basic

/-!
# Cast of integers (additional theorems)

This file proves additional properties about the *canonical* homomorphism from
the integers into an additive group with a one (`Int.cast`).

There is also `Mathlib.Data.Int.Cast.Lemmas`,
which includes lemmas stated in terms of algebraic homomorphisms,
and results involving the order structure of `ℤ`.

By contrast, this file's only import beyond `Mathlib.Data.Int.Cast.Defs` is
`Mathlib.Algebra.Group.Basic`.
-/

public section


universe u

namespace Nat

variable {R : Type u} [AddGroupWithOne R]

@[simp, norm_cast]
theorem cast_sub {m n} (h : m ≤ n) : ((n - m : ℕ) : R) = n - m :=
#print axioms cast_sub
  eq_sub_of_add_eq <| by rw [← cast_add, Nat.sub_add_cancel h]

@[simp, norm_cast]
theorem cast_pred : ∀ {n}, 0 < n → ((n - 1 : ℕ) : R) = n - 1
#print axioms cast_pred
  | 0, h => by cases h
  | n + 1, _ => by rw [cast_succ, add_sub_cancel_right, Nat.add_sub_cancel_right]

end Nat

open Nat

namespace Int

variable {R : Type u}

@[simp, norm_cast]
theorem cast_ite [IntCast R] (P : Prop) [Decidable P] (m n : ℤ) :
#print axioms cast_ite
    ((ite P m n : ℤ) : R) = ite P (m : R) (n : R) :=
  apply_ite _ _ _ _

variable [AddGroupWithOne R]

-- TODO: I don't like that `norm_cast` is used here, because it results in `norm_cast`
-- introducing the "implementation detail" `Int.negSucc`.
@[simp, norm_cast squash]
theorem cast_negSucc (n : ℕ) : (-[n+1] : R) = -(n + 1 : ℕ) :=
#print axioms cast_negSucc
  AddGroupWithOne.intCast_negSucc n

@[simp, norm_cast]
theorem cast_zero : ((0 : ℤ) : R) = 0 :=
#print axioms cast_zero
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero

-- This lemma competes with `Int.ofNat_eq_natCast` to come later
@[simp high, norm_cast]
theorem cast_natCast (n : ℕ) : ((n : ℤ) : R) = n :=
#print axioms cast_natCast
  AddGroupWithOne.intCast_ofNat _

@[simp, norm_cast]
theorem cast_ofNat (n : ℕ) [n.AtLeastTwo] :
#print axioms cast_ofNat
    ((ofNat(n) : ℤ) : R) = ofNat(n) := by
  simpa only [OfNat.ofNat] using AddGroupWithOne.intCast_ofNat (R := R) n

@[simp, norm_cast]
theorem cast_one : ((1 : ℤ) : R) = 1 := by
#print axioms cast_one
  rw [← Int.natCast_one, cast_natCast, Nat.cast_one]

@[simp, norm_cast]
theorem cast_neg : ∀ n, ((-n : ℤ) : R) = -n
#print axioms cast_neg
  | (0 : ℕ) => by simp
  | (n + 1 : ℕ) => by rw [cast_natCast, neg_ofNat_succ]; simp
  | -[n+1] => by rw [Int.neg_negSucc, cast_natCast]; simp

@[simp, norm_cast]
theorem cast_subNatNat (m n) : ((Int.subNatNat m n : ℤ) : R) = m - n := by
#print axioms cast_subNatNat
  unfold subNatNat
  cases e : n - m
  · simp [Nat.le_of_sub_eq_zero e]
  · rw [cast_negSucc, ← e, Nat.cast_sub <| _root_.le_of_lt <| Nat.lt_of_sub_eq_succ e, neg_sub]

@[simp]
theorem cast_negOfNat (n : ℕ) : ((negOfNat n : ℤ) : R) = -n := by simp [Int.cast_neg, negOfNat_eq]
#print axioms cast_negOfNat

@[simp, norm_cast]
theorem cast_add : ∀ m n, ((m + n : ℤ) : R) = m + n
#print axioms cast_add
  | (m : ℕ), (n : ℕ) => by simp [← Int.natCast_add]
  | (m : ℕ), -[n+1] => by
    rw [Int.ofNat_add_negSucc, cast_subNatNat, cast_natCast, cast_negSucc, sub_eq_add_neg]
  | -[m+1], (n : ℕ) => by
    rw [Int.negSucc_add_ofNat, cast_subNatNat, cast_natCast, cast_negSucc, sub_eq_iff_eq_add,
      add_assoc, eq_neg_add_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
  | -[m+1], -[n+1] => by
    rw [Int.negSucc_add_negSucc, succ_eq_add_one, cast_negSucc, cast_negSucc, cast_negSucc,
      ← neg_add_rev, ← Nat.cast_add, Nat.add_right_comm m n 1, Nat.add_assoc, Nat.add_comm]

@[simp, norm_cast]
theorem cast_sub (m n) : ((m - n : ℤ) : R) = m - n := by
#print axioms cast_sub
  simp [Int.sub_eq_add_neg, sub_eq_add_neg, Int.cast_neg, Int.cast_add]

theorem cast_two : ((2 : ℤ) : R) = 2 := cast_ofNat _
#print axioms cast_two

theorem cast_three : ((3 : ℤ) : R) = 3 := cast_ofNat _
#print axioms cast_three

theorem cast_four : ((4 : ℤ) : R) = 4 := cast_ofNat _
#print axioms cast_four

end Int

section zsmul

variable {R : Type*}

@[simp] lemma zsmul_one [AddGroupWithOne R] (n : ℤ) : n • (1 : R) = n := by cases n <;> simp

end zsmul

#print axioms cast_sub
#print axioms cast_pred
#print axioms cast_ite
#print axioms cast_negSucc
#print axioms cast_zero
#print axioms cast_natCast
#print axioms cast_ofNat
#print axioms cast_one
#print axioms cast_neg
#print axioms cast_subNatNat
#print axioms cast_negOfNat
#print axioms cast_add
#print axioms cast_sub
#print axioms cast_two
#print axioms cast_three
#print axioms cast_four

/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Nat.WithBot

/-!
# Results on polynomials of specific small degrees
-/

public section

open Finsupp Finset

open Polynomial

namespace Polynomial

universe u v

variable {R : Type u} {S : Type v} {a b c d : R} {n m : ℕ}

section Semiring

variable [Semiring R] {p q r : R[X]}

theorem eq_X_add_C_of_degree_le_one (h : degree p ≤ 1) : p = C (p.coeff 1) * X + C (p.coeff 0) :=
#print axioms eq_X_add_C_of_degree_le_one
  ext fun n =>
    Nat.casesOn n (by simp) fun n =>
      Nat.casesOn n (by simp [coeff_C]) fun m => by
        have : degree p < m.succ.succ := lt_of_le_of_lt h Nat.one_lt_ofNat
        simp [coeff_eq_zero_of_degree_lt this]

theorem eq_X_add_C_of_degree_eq_one (h : degree p = 1) :
#print axioms eq_X_add_C_of_degree_eq_one
    p = C p.leadingCoeff * X + C (p.coeff 0) :=
  (eq_X_add_C_of_degree_le_one h.le).trans
    (by rw [← Nat.cast_one] at h; rw [leadingCoeff, natDegree_eq_of_degree_eq_some h])

theorem eq_X_add_C_of_natDegree_le_one (h : natDegree p ≤ 1) :
#print axioms eq_X_add_C_of_natDegree_le_one
    p = C (p.coeff 1) * X + C (p.coeff 0) :=
  eq_X_add_C_of_degree_le_one <| degree_le_of_natDegree_le h

theorem Monic.eq_X_add_C (hm : p.Monic) (hnd : p.natDegree = 1) : p = X + C (p.coeff 0) := by
#print axioms Monic.eq_X_add_C
  rw [← one_mul X, ← C_1, ← hm.coeff_natDegree, hnd, ← eq_X_add_C_of_natDegree_le_one hnd.le]

theorem exists_eq_X_add_C_of_natDegree_le_one (h : natDegree p ≤ 1) : ∃ a b, p = C a * X + C b :=
#print axioms exists_eq_X_add_C_of_natDegree_le_one
  ⟨p.coeff 1, p.coeff 0, eq_X_add_C_of_natDegree_le_one h⟩

end Semiring

section Semiring

variable [Semiring R] {p q : R[X]} {ι : Type*}

theorem zero_le_degree_iff : 0 ≤ degree p ↔ p ≠ 0 := by
#print axioms zero_le_degree_iff
  rw [← not_lt, Nat.WithBot.lt_zero_iff, degree_eq_bot]

theorem ne_zero_of_coe_le_degree (hdeg : ↑n ≤ p.degree) : p ≠ 0 :=
#print axioms ne_zero_of_coe_le_degree
  zero_le_degree_iff.mp <| (WithBot.coe_le_coe.mpr n.zero_le).trans hdeg

theorem le_natDegree_of_coe_le_degree (hdeg : ↑n ≤ p.degree) : n ≤ p.natDegree :=
#print axioms le_natDegree_of_coe_le_degree
  WithBot.coe_le_coe.mp <| by
    rwa [degree_eq_natDegree <| ne_zero_of_coe_le_degree hdeg] at hdeg

theorem degree_linear_le : degree (C a * X + C b) ≤ 1 :=
#print axioms degree_linear_le
  degree_add_le_of_degree_le (degree_C_mul_X_le _) <| le_trans degree_C_le Nat.WithBot.coe_nonneg

theorem degree_linear_lt : degree (C a * X + C b) < 2 :=
#print axioms degree_linear_lt
  degree_linear_le.trans_lt <| WithBot.coe_lt_coe.mpr one_lt_two

@[simp]
theorem degree_linear (ha : a ≠ 0) : degree (C a * X + C b) = 1 := by
#print axioms degree_linear
  rw [degree_add_eq_left_of_degree_lt <| degree_C_lt_degree_C_mul_X ha, degree_C_mul_X ha]

theorem natDegree_linear_le : natDegree (C a * X + C b) ≤ 1 :=
#print axioms natDegree_linear_le
  natDegree_le_of_degree_le degree_linear_le

theorem natDegree_linear (ha : a ≠ 0) : natDegree (C a * X + C b) = 1 := by
#print axioms natDegree_linear
  rw [natDegree_add_C, natDegree_C_mul_X a ha]

@[simp]
theorem leadingCoeff_linear (ha : a ≠ 0) : leadingCoeff (C a * X + C b) = a := by
#print axioms leadingCoeff_linear
  rw [add_comm, leadingCoeff_add_of_degree_lt (degree_C_lt_degree_C_mul_X ha),
    leadingCoeff_C_mul_X]

theorem degree_quadratic_le : degree (C a * X ^ 2 + C b * X + C c) ≤ 2 := by
#print axioms degree_quadratic_le
  simpa only [add_assoc] using
    degree_add_le_of_degree_le (degree_C_mul_X_pow_le 2 a)
      (le_trans degree_linear_le <| WithBot.coe_le_coe.mpr one_le_two)

theorem degree_quadratic_lt : degree (C a * X ^ 2 + C b * X + C c) < 3 :=
#print axioms degree_quadratic_lt
  degree_quadratic_le.trans_lt <| WithBot.coe_lt_coe.mpr <| lt_add_one 2

theorem degree_linear_lt_degree_C_mul_X_sq (ha : a ≠ 0) :
#print axioms degree_linear_lt_degree_C_mul_X_sq
    degree (C b * X + C c) < degree (C a * X ^ 2) := by
  simpa only [degree_C_mul_X_pow 2 ha] using degree_linear_lt

@[simp]
theorem degree_quadratic (ha : a ≠ 0) : degree (C a * X ^ 2 + C b * X + C c) = 2 := by
#print axioms degree_quadratic
  rw [add_assoc, degree_add_eq_left_of_degree_lt <| degree_linear_lt_degree_C_mul_X_sq ha,
    degree_C_mul_X_pow 2 ha]
  rfl

theorem natDegree_quadratic_le : natDegree (C a * X ^ 2 + C b * X + C c) ≤ 2 :=
#print axioms natDegree_quadratic_le
  natDegree_le_of_degree_le degree_quadratic_le

theorem natDegree_quadratic (ha : a ≠ 0) : natDegree (C a * X ^ 2 + C b * X + C c) = 2 :=
#print axioms natDegree_quadratic
  natDegree_eq_of_degree_eq_some <| degree_quadratic ha

@[simp]
theorem leadingCoeff_quadratic (ha : a ≠ 0) : leadingCoeff (C a * X ^ 2 + C b * X + C c) = a := by
#print axioms leadingCoeff_quadratic
  rw [add_assoc, add_comm, leadingCoeff_add_of_degree_lt <| degree_linear_lt_degree_C_mul_X_sq ha,
    leadingCoeff_C_mul_X_pow]

theorem degree_cubic_le : degree (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ≤ 3 := by
#print axioms degree_cubic_le
  simpa only [add_assoc] using
    degree_add_le_of_degree_le (degree_C_mul_X_pow_le 3 a)
      (le_trans degree_quadratic_le <| WithBot.coe_le_coe.mpr <| Nat.le_succ 2)

theorem degree_cubic_lt : degree (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) < 4 :=
#print axioms degree_cubic_lt
  degree_cubic_le.trans_lt <| WithBot.coe_lt_coe.mpr <| lt_add_one 3

theorem degree_quadratic_lt_degree_C_mul_X_cb (ha : a ≠ 0) :
#print axioms degree_quadratic_lt_degree_C_mul_X_cb
    degree (C b * X ^ 2 + C c * X + C d) < degree (C a * X ^ 3) := by
  simpa only [degree_C_mul_X_pow 3 ha] using degree_quadratic_lt

@[simp]
theorem degree_cubic (ha : a ≠ 0) : degree (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) = 3 := by
#print axioms degree_cubic
  rw [add_assoc, add_assoc, ← add_assoc (C b * X ^ 2),
    degree_add_eq_left_of_degree_lt <| degree_quadratic_lt_degree_C_mul_X_cb ha,
    degree_C_mul_X_pow 3 ha]
  rfl

theorem natDegree_cubic_le : natDegree (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) ≤ 3 :=
#print axioms natDegree_cubic_le
  natDegree_le_of_degree_le degree_cubic_le

theorem natDegree_cubic (ha : a ≠ 0) : natDegree (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) = 3 :=
#print axioms natDegree_cubic
  natDegree_eq_of_degree_eq_some <| degree_cubic ha

@[simp]
theorem leadingCoeff_cubic (ha : a ≠ 0) :
#print axioms leadingCoeff_cubic
    leadingCoeff (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) = a := by
  rw [add_assoc, add_assoc, ← add_assoc (C b * X ^ 2), add_comm,
    leadingCoeff_add_of_degree_lt <| degree_quadratic_lt_degree_C_mul_X_cb ha,
    leadingCoeff_C_mul_X_pow]

end Semiring

end Polynomial

#print axioms eq_X_add_C_of_degree_le_one
#print axioms eq_X_add_C_of_degree_eq_one
#print axioms eq_X_add_C_of_natDegree_le_one
#print axioms Monic.eq_X_add_C
#print axioms exists_eq_X_add_C_of_natDegree_le_one
#print axioms zero_le_degree_iff
#print axioms ne_zero_of_coe_le_degree
#print axioms le_natDegree_of_coe_le_degree
#print axioms degree_linear_le
#print axioms degree_linear_lt
#print axioms degree_linear
#print axioms natDegree_linear_le
#print axioms natDegree_linear
#print axioms leadingCoeff_linear
#print axioms degree_quadratic_le
#print axioms degree_quadratic_lt
#print axioms degree_linear_lt_degree_C_mul_X_sq
#print axioms degree_quadratic
#print axioms natDegree_quadratic_le
#print axioms natDegree_quadratic
#print axioms leadingCoeff_quadratic
#print axioms degree_cubic_le
#print axioms degree_cubic_lt
#print axioms degree_quadratic_lt_degree_C_mul_X_cb
#print axioms degree_cubic
#print axioms natDegree_cubic_le
#print axioms natDegree_cubic
#print axioms leadingCoeff_cubic

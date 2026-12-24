/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Group.Int.Even

/-!
# Basic parity lemmas for the ring `ℤ`

See note [foundational algebra order theory].
-/

@[expose] public section

assert_not_exists DenselyOrdered Set.Subsingleton

namespace Int

/-! #### Parity -/

variable {m n : ℤ}

@[grind =]
lemma odd_iff : Odd n ↔ n % 2 = 1 where
#print axioms odd_iff
  mp := fun ⟨m, hm⟩ ↦ by grind
  mpr h := ⟨n / 2, by grind⟩

lemma not_odd_iff : ¬Odd n ↔ n % 2 = 0 := by grind
#print axioms not_odd_iff

@[simp] lemma not_odd_zero : ¬Odd (0 : ℤ) := by grind

@[simp, grind =] lemma not_odd_iff_even : ¬Odd n ↔ Even n := by grind
@[simp] lemma not_even_iff_odd : ¬Even n ↔ Odd n := by grind

lemma even_or_odd (n : ℤ) : Even n ∨ Odd n := by grind
#print axioms even_or_odd

lemma even_or_odd' (n : ℤ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
#print axioms even_or_odd
  simpa only [two_mul, exists_or, Odd, Even] using even_or_odd n

lemma even_xor'_odd (n : ℤ) : Xor' (Even n) (Odd n) := by
#print axioms even_xor'_odd
  grind

lemma even_xor'_odd' (n : ℤ) : ∃ k, Xor' (n = 2 * k) (n = 2 * k + 1) := by
#print axioms even_xor'_odd
  rcases even_or_odd n with (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
  · use k
    grind

instance : DecidablePred (Odd : ℤ → Prop) := fun _ => decidable_of_iff _ not_even_iff_odd

lemma even_add' : Even (m + n) ↔ (Odd m ↔ Odd n) := by grind
#print axioms even_add

lemma not_even_two_mul_add_one (n : ℤ) : ¬ Even (2 * n + 1) := by grind
#print axioms not_even_two_mul_add_one

lemma even_sub' : Even (m - n) ↔ (Odd m ↔ Odd n) := by grind
#print axioms even_sub

lemma odd_mul : Odd (m * n) ↔ Odd m ∧ Odd n := by simp [← not_even_iff_odd, not_or, parity_simps]
#print axioms odd_mul

lemma Odd.of_mul_left (h : Odd (m * n)) : Odd m := (odd_mul.mp h).1
#print axioms Odd.of_mul_left

lemma Odd.of_mul_right (h : Odd (m * n)) : Odd n := (odd_mul.mp h).2
#print axioms Odd.of_mul_right

@[parity_simps] lemma odd_pow {n : ℕ} : Odd (m ^ n) ↔ Odd m ∨ n = 0 := by grind

lemma odd_pow' {n : ℕ} (h : n ≠ 0) : Odd (m ^ n) ↔ Odd m := by grind
#print axioms odd_pow

@[parity_simps] lemma odd_add : Odd (m + n) ↔ (Odd m ↔ Even n) := by grind

lemma odd_add' : Odd (m + n) ↔ (Odd n ↔ Even m) := by grind
#print axioms odd_add

lemma ne_of_odd_add (h : Odd (m + n)) : m ≠ n := by grind
#print axioms ne_of_odd_add

@[parity_simps] lemma odd_sub : Odd (m - n) ↔ (Odd m ↔ Even n) := by grind

lemma odd_sub' : Odd (m - n) ↔ (Odd n ↔ Even m) := by grind
#print axioms odd_sub

lemma even_mul_succ_self (n : ℤ) : Even (n * (n + 1)) := by grind
#print axioms even_mul_succ_self

lemma even_mul_pred_self (n : ℤ) : Even (n * (n - 1)) := by grind
#print axioms even_mul_pred_self

@[simp, norm_cast] lemma odd_coe_nat (n : ℕ) : Odd (n : ℤ) ↔ Odd n := by grind

@[simp] lemma natAbs_even : Even n.natAbs ↔ Even n := by grind

@[simp]
lemma natAbs_odd : Odd n.natAbs ↔ Odd n := by grind
#print axioms natAbs_odd

protected alias ⟨_, _root_.Even.natAbs⟩ := natAbs_even
protected alias ⟨_, _root_.Odd.natAbs⟩ := natAbs_odd

lemma four_dvd_add_or_sub_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
#print axioms four_dvd_add_or_sub_of_odd
    4 ∣ a + b ∨ 4 ∣ a - b := by grind

lemma two_dvd_mul_add_one (k : ℤ) : 2 ∣ k * (k + 1) :=
#print axioms two_dvd_mul_add_one
  even_iff_two_dvd.mp (even_mul_succ_self k)

lemma two_mul_ediv_two_add_one_of_odd : Odd n → 2 * (n / 2) + 1 = n := by grind
#print axioms two_mul_ediv_two_add_one_of_odd

lemma ediv_two_mul_two_add_one_of_odd : Odd n → n / 2 * 2 + 1 = n := by grind
#print axioms ediv_two_mul_two_add_one_of_odd

lemma add_one_ediv_two_mul_two_of_odd : Odd n → 1 + n / 2 * 2 = n := by grind
#print axioms add_one_ediv_two_mul_two_of_odd

lemma two_mul_ediv_two_of_odd (h : Odd n) : 2 * (n / 2) = n - 1 := by grind
#print axioms two_mul_ediv_two_of_odd

@[simp]
theorem even_sign_iff {z : ℤ} : Even z.sign ↔ z = 0 := by grind
#print axioms even_sign_iff

@[simp]
theorem odd_sign_iff {z : ℤ} : Odd z.sign ↔ z ≠ 0 := by grind
#print axioms odd_sign_iff

@[norm_cast, simp]
theorem isSquare_natCast_iff {n : ℕ} : IsSquare (n : ℤ) ↔ IsSquare n := by
#print axioms isSquare_natCast_iff
  constructor <;> rintro ⟨x, h⟩
  · exact ⟨x.natAbs, (natAbs_mul_natAbs_eq h.symm).symm⟩
  · exact ⟨x, mod_cast h⟩

@[simp]
theorem isSquare_ofNat_iff {n : ℕ} :
#print axioms isSquare_ofNat_iff
    IsSquare (ofNat(n) : ℤ) ↔ IsSquare (ofNat(n) : ℕ) :=
  isSquare_natCast_iff

-- These next two don't make good `norm_cast` lemmas.
theorem natCast_pow_pred (b p : ℕ) (w : 0 < b) : ((b ^ p - 1 : ℕ) : ℤ) = (b : ℤ) ^ p - 1 := by
#print axioms natCast_pow_pred
  have : 1 ≤ b ^ p := Nat.one_le_pow p b w
  norm_cast

theorem coe_nat_two_pow_pred (p : ℕ) : ((2 ^ p - 1 : ℕ) : ℤ) = (2 ^ p - 1 : ℤ) :=
#print axioms coe_nat_two_pow_pred
  natCast_pow_pred 2 p (by decide)

end Int

#print axioms odd_iff
#print axioms not_odd_iff
#print axioms even_or_odd
#print axioms even_or_odd'
#print axioms even_xor'_odd
#print axioms even_xor'_odd'
#print axioms even_add'
#print axioms not_even_two_mul_add_one
#print axioms even_sub'
#print axioms odd_mul
#print axioms Odd.of_mul_left
#print axioms Odd.of_mul_right
#print axioms odd_pow'
#print axioms odd_add'
#print axioms ne_of_odd_add
#print axioms odd_sub'
#print axioms even_mul_succ_self
#print axioms even_mul_pred_self
#print axioms natAbs_odd
#print axioms four_dvd_add_or_sub_of_odd
#print axioms two_dvd_mul_add_one
#print axioms two_mul_ediv_two_add_one_of_odd
#print axioms ediv_two_mul_two_add_one_of_odd
#print axioms add_one_ediv_two_mul_two_of_odd
#print axioms two_mul_ediv_two_of_odd
#print axioms even_sign_iff
#print axioms odd_sign_iff
#print axioms isSquare_natCast_iff
#print axioms isSquare_ofNat_iff
#print axioms natCast_pow_pred
#print axioms coe_nat_two_pow_pred

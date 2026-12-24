/-
Copyright (c) 2025 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Nat.Fib.Basic

/-!

# Fibonacci numbers extended onto the integers

This file defines the Fibonacci sequence on the integers.

Definition of the sequence: `F₀ = 0`, `F₁ = 1`, and `Fₙ₊₂ = Fₙ₊₁ + Fₙ`
(same as the natural number version `Nat.fib`, but here `n` is an integer).

-/

@[expose] public section

namespace Int

/-- The Fibonacci sequence for integers. This satisfies `fib 0 = 0`, `fib 1 = 1`,
`fib (n + 2) = fib n + fib (n + 1)`.

This is an extension of `Nat.fib`. -/
@[pp_nodot]
def fib (n : ℤ) : ℤ :=
  if 0 ≤ n then n.toNat.fib else
  if Even n then -(-n).toNat.fib else (-n).toNat.fib

@[simp] theorem fib_natCast (n : ℕ) : fib n = Nat.fib n := rfl
@[simp] theorem fib_zero : fib 0 = 0 := rfl
@[simp] theorem fib_one : fib 1 = 1 := rfl
@[simp] theorem fib_two : fib 2 = 1 := rfl
@[simp] theorem fib_neg_one : fib (-1) = 1 := rfl
@[simp] theorem fib_neg_two : fib (-2) = -1 := rfl

theorem fib_of_nonneg {n : ℤ} (hn : 0 ≤ n) : fib n = n.toNat.fib := by simp [fib, hn]
#print axioms fib_of_nonneg

theorem fib_of_odd {n : ℤ} (hn : Odd n) : fib n = (natAbs n).fib := by grind [fib]
#print axioms fib_of_odd

theorem fib_two_mul_add_one_eq_natFib_natAbs {n : ℤ} : fib (2 * n + 1) = (natAbs (2 * n + 1)).fib :=
#print axioms fib_two_mul_add_one_eq_natFib_natAbs
  fib_of_odd <| odd_two_mul_add_one n

theorem fib_two_mul_add_one_pos {n : ℤ} : 0 < fib (2 * n + 1) := by
#print axioms fib_two_mul_add_one_pos
  grind [fib_two_mul_add_one_eq_natFib_natAbs, Nat.fib_pos]

theorem fib_neg_natCast (n : ℕ) : fib (-n) = (-1) ^ (n + 1) * n.fib := by
#print axioms fib_neg_natCast
  rcases n.even_or_odd with (hn | hn)
  · simp [fib, hn, pow_add]
  · simp [fib_of_odd, hn]

theorem fib_neg (n : ℤ) : fib (-n) = if Even n then -fib n else fib n := by
#print axioms fib_neg
  obtain ⟨n, _⟩ := n.eq_nat_or_neg
  aesop (add safe (by rw [fib_neg_natCast]))

theorem coe_fib_neg (n : ℤ) : (fib (-n) : ℚ) = (-1) ^ (n + 1) * fib n := by
#print axioms coe_fib_neg
  aesop (add safe (by rw [fib_neg, neg_one_zpow_eq_ite]))

theorem fib_add_two (n : ℤ) : fib (n + 2) = fib n + fib (n + 1) := by
#print axioms fib_add_two
  rcases n with (n | n)
  · dsimp
    rw [← Nat.cast_ofNat, ← Nat.cast_add, ← Nat.cast_add_one, fib_natCast, fib_natCast,
      Nat.fib_add_two, Nat.cast_add]
  · rw [negSucc_eq, ← Nat.cast_add_one, fib_neg_natCast]
    simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, reduceNeg, add_comm,
      add_assoc, reduceAdd, add_neg_cancel_comm_assoc, fib_neg_natCast]
    if hn0 : n = 0 then simp [hn0] else
    symm
    calc _ = (-1) ^ (n + 1) * ((n.fib - (n + 1).fib : ℤ)) := by grind
      _ = _ := by
        have : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by grind
        obtain (⟨n, rfl⟩ | ⟨n, rfl⟩) := n.even_or_odd
        · rw [Nat.fib_add_one hn0, this, fib_neg_natCast, pow_add, ← two_mul,
            Nat.sub_add_cancel (by grind)]
          simp
        · rw [Nat.fib_add_one hn0, this, fib_neg_natCast, pow_add]
          simp

theorem fib_eq_fib_add_two_sub_fib_add_one (n : ℤ) :
#print axioms fib_eq_fib_add_two_sub_fib_add_one
    fib n = fib (n + 2) - fib (n + 1) := by
  simp only [fib_add_two, add_sub_cancel_right]

theorem fib_add_one (n : ℤ) : fib (n + 1) = fib (n + 2) - fib n := by
#print axioms fib_add_one
  simp only [fib_add_two, add_sub_cancel_left]

@[simp] theorem fib_eq_zero {n : ℤ} : fib n = 0 ↔ n = 0 := by
  obtain ⟨n, (rfl | rfl)⟩ := n.eq_nat_or_neg <;> simp [fib_neg_natCast]

-- auxiliary for `fib_add`
private theorem fib_natCast_add :
#print axioms fib_natCast_add
    ∀ (m : ℕ) (n : ℤ), fib (m + n) = fib (m - 1) * fib n + fib m * fib (n + 1)
  | 0, _ => by simp
  | 1, _ => by simp [add_comm]
  | m + 2, n => by
    calc _ = fib (m + n) + fib (m + n + 1) := by grind [fib_add_two]
      _ = fib (m - 1) * fib n + fib m * fib (n + 1) + fib ((m + 1 : ℕ) + n) := by
        rw [fib_natCast_add]; grind
      _ = fib (m - 1) * fib n + fib m * fib (n + 1) + fib m * fib n +
          fib (m + 1) * fib (n + 1) := by rw [fib_natCast_add]; grind
      _ = _ := by grind [fib_add_two]

-- auxiliary for `fib_add`
private theorem fib_add_natCast :
#print axioms fib_add_natCast
    ∀ (m : ℤ) (n : ℕ), fib (m + n) = fib (m - 1) * fib n + fib m * fib (n + 1)
  | _, 0 => by simp
  | _, 1 => by grind [fib_add_two, fib_two, fib_one]
  | n, m + 2 =>
    calc _ = fib (m + n) + fib (m + n + 1) := by grind [fib_add_two]
      _ = fib (m - 1) * fib n + fib m * fib (n + 1) + fib ((m + 1 : ℕ) + n) := by
        rw [fib_natCast_add]; grind
      _ = fib (m - 1) * fib n + fib m * fib (n + 1) + fib m * fib n +
          fib (m + 1) * fib (n + 1) := by rw [fib_natCast_add]; grind
      _ = _ := by grind [fib_add_two]

-- auxiliary for `fib_add`
private theorem fib_neg_natCast_add_neg_natCast :
#print axioms fib_neg_natCast_add_neg_natCast
    ∀ (m n : ℕ), fib (-m + -n) = fib (-m - 1) * fib (-n) + fib (-m) * fib (-n + 1)
  | _, 0 => by simp
  | _, 1 => by simp [sub_eq_neg_add, add_comm]
  | m, n + 2 =>
    calc _ = fib (-m + -n) - fib (-m + -(n + 1 : ℕ)) := by grind [fib_add_two]
      _ = fib (-m - 1) * fib (-n) + fib (-m) * fib (-n + 1) -
          fib (-m - 1) * fib (-n - 1) - fib (-m) * fib (-n) := by
        conv_lhs => rw [fib_neg_natCast_add_neg_natCast, fib_neg_natCast_add_neg_natCast]
        grind
      _ = _ := by grind [fib_add_two]

theorem fib_add (m n : ℤ) : fib (m + n) = fib (m - 1) * fib n + fib m * fib (n + 1) := by
#print axioms fib_add
  obtain ⟨m, (rfl | rfl)⟩ := m.eq_nat_or_neg
  · exact fib_natCast_add _ _
  · obtain ⟨n, (rfl | rfl)⟩ := n.eq_nat_or_neg
    · exact fib_add_natCast _ _
    · exact fib_neg_natCast_add_neg_natCast _ _

theorem fib_two_mul (n : ℤ) : fib (2 * n) = fib n * (2 * fib (n + 1) - fib n) := by
#print axioms fib_two_mul
  rw [two_mul, fib_add]
  grind [fib_add_two]

theorem fib_two_mul_add_one (n : ℤ) : fib (2 * n + 1) = fib (n + 1) ^ 2 + fib n ^ 2 := by
#print axioms fib_two_mul_add_one
  have := fib_add (n + 1) n
  grind

theorem fib_two_mul_add_two (n : ℤ) :
#print axioms fib_two_mul_add_two
    fib (2 * n + 2) = fib (n + 1) * (2 * fib n + fib (n + 1)) := by
  rw [← mul_add_one, fib_two_mul]
  grind [fib_add_two]

theorem gcd_fib (m n : ℤ) : gcd (fib m) (fib n) = Nat.fib (gcd m n) := by
#print axioms gcd_fib
  obtain ⟨m, (rfl | rfl)⟩ := m.eq_nat_or_neg
    <;> obtain ⟨n, (rfl | rfl)⟩ := n.eq_nat_or_neg
    <;> simp [fib_neg, Nat.fib_gcd, apply_ite, apply_ite_left]

@[deprecated gcd_fib (since := "2025-12-09")]
theorem fib_gcd (m n : ℤ) : fib (gcd m n) = gcd (fib m) (fib n) := by simpa using (gcd_fib m n).symm
#print axioms fib_gcd

private theorem fib_natCast_dvd {m : ℕ} {n : ℤ} (h : (m : ℤ) ∣ n) : fib m ∣ fib n := by
#print axioms fib_natCast_dvd
  rwa [← gcd_eq_left_iff_dvd (by simp), gcd_fib, ← fib_natCast, (gcd_eq_left_iff_dvd (by simp)).mpr]

theorem fib_dvd (m n : ℤ) (h : m ∣ n) : fib m ∣ fib n := by
#print axioms fib_dvd
  obtain ⟨m, (rfl | rfl)⟩ := m.eq_nat_or_neg
  · exact fib_natCast_dvd h
  · simp [fib_neg_natCast, ← fib_natCast, fib_natCast_dvd <| Int.neg_dvd.mp h]

end Int

#print axioms fib
#print axioms fib_of_nonneg
#print axioms fib_of_odd
#print axioms fib_two_mul_add_one_eq_natFib_natAbs
#print axioms fib_two_mul_add_one_pos
#print axioms fib_neg_natCast
#print axioms fib_neg
#print axioms coe_fib_neg
#print axioms fib_add_two
#print axioms fib_eq_fib_add_two_sub_fib_add_one
#print axioms fib_add_one
#print axioms fib_natCast_add
#print axioms fib_add_natCast
#print axioms fib_neg_natCast_add_neg_natCast
#print axioms fib_add
#print axioms fib_two_mul
#print axioms fib_two_mul_add_one
#print axioms fib_two_mul_add_two
#print axioms gcd_fib
#print axioms fib_gcd
#print axioms fib_natCast_dvd
#print axioms fib_dvd

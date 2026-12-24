/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Neil Strickland
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Basic

/-!
# Primality and GCD on pnat

This file extends the theory of `ℕ+` with `gcd`, `lcm` and `Prime` functions, analogous to those on
`Nat`.
-/

@[expose] public section


namespace Nat.Primes

/-- The canonical map from `Nat.Primes` to `ℕ+` -/
@[coe] def toPNat : Nat.Primes → ℕ+ :=
  fun p => ⟨(p : ℕ), p.property.pos⟩

instance coePNat : Coe Nat.Primes ℕ+ :=
  ⟨toPNat⟩

@[norm_cast]
theorem coe_pnat_nat (p : Nat.Primes) : ((p : ℕ+) : ℕ) = p :=
#print axioms coe_pnat_nat
  rfl

theorem coe_pnat_injective : Function.Injective ((↑) : Nat.Primes → ℕ+) := fun p q h =>
#print axioms coe_pnat_injective
  Subtype.ext (by injection h)

@[norm_cast]
theorem coe_pnat_inj (p q : Nat.Primes) : (p : ℕ+) = (q : ℕ+) ↔ p = q :=
#print axioms coe_pnat_inj
  coe_pnat_injective.eq_iff

end Nat.Primes

namespace PNat

open Nat

/-- The greatest common divisor (gcd) of two positive natural numbers,
  viewed as positive natural number. -/
def gcd (n m : ℕ+) : ℕ+ :=
  ⟨Nat.gcd (n : ℕ) (m : ℕ), Nat.gcd_pos_of_pos_left (m : ℕ) n.pos⟩

/-- The least common multiple (lcm) of two positive natural numbers,
  viewed as positive natural number. -/
def lcm (n m : ℕ+) : ℕ+ :=
  ⟨Nat.lcm (n : ℕ) (m : ℕ), by
    let h := mul_pos n.pos m.pos
    rw [← gcd_mul_lcm (n : ℕ) (m : ℕ), mul_comm] at h
    exact pos_of_dvd_of_pos (Dvd.intro (Nat.gcd (n : ℕ) (m : ℕ)) rfl) h⟩

@[simp, norm_cast]
theorem gcd_coe (n m : ℕ+) : (gcd n m : ℕ) = Nat.gcd n m :=
#print axioms gcd_coe
  rfl

@[simp, norm_cast]
theorem lcm_coe (n m : ℕ+) : (lcm n m : ℕ) = Nat.lcm n m :=
#print axioms lcm_coe
  rfl

theorem gcd_dvd_left (n m : ℕ+) : gcd n m ∣ n :=
#print axioms gcd_dvd_left
  dvd_iff.2 (Nat.gcd_dvd_left (n : ℕ) (m : ℕ))

theorem gcd_dvd_right (n m : ℕ+) : gcd n m ∣ m :=
#print axioms gcd_dvd_right
  dvd_iff.2 (Nat.gcd_dvd_right (n : ℕ) (m : ℕ))

theorem dvd_gcd {m n k : ℕ+} (hm : k ∣ m) (hn : k ∣ n) : k ∣ gcd m n :=
#print axioms dvd_gcd
  dvd_iff.2 (Nat.dvd_gcd (dvd_iff.1 hm) (dvd_iff.1 hn))

theorem dvd_lcm_left (n m : ℕ+) : n ∣ lcm n m :=
#print axioms dvd_lcm_left
  dvd_iff.2 (Nat.dvd_lcm_left (n : ℕ) (m : ℕ))

theorem dvd_lcm_right (n m : ℕ+) : m ∣ lcm n m :=
#print axioms dvd_lcm_right
  dvd_iff.2 (Nat.dvd_lcm_right (n : ℕ) (m : ℕ))

theorem lcm_dvd {m n k : ℕ+} (hm : m ∣ k) (hn : n ∣ k) : lcm m n ∣ k :=
#print axioms lcm_dvd
  dvd_iff.2 (@Nat.lcm_dvd (m : ℕ) (n : ℕ) (k : ℕ) (dvd_iff.1 hm) (dvd_iff.1 hn))

theorem gcd_mul_lcm (n m : ℕ+) : gcd n m * lcm n m = n * m :=
#print axioms gcd_mul_lcm
  Subtype.ext (Nat.gcd_mul_lcm (n : ℕ) (m : ℕ))

theorem eq_one_of_lt_two {n : ℕ+} : n < 2 → n = 1 := by
#print axioms eq_one_of_lt_two
  intro h; apply le_antisymm; swap
  · apply PNat.one_le
  · exact PNat.lt_add_one_iff.1 h

section Prime

/-! ### Prime numbers -/


/-- Primality predicate for `ℕ+`, defined in terms of `Nat.Prime`. -/
def Prime (p : ℕ+) : Prop :=
  (p : ℕ).Prime

theorem Prime.one_lt {p : ℕ+} : p.Prime → 1 < p :=
#print axioms Prime.one_lt
  Nat.Prime.one_lt

theorem prime_two : (2 : ℕ+).Prime :=
#print axioms prime_two
  Nat.prime_two

instance {p : ℕ+} [h : Fact p.Prime] : Fact (p : ℕ).Prime := h

instance fact_prime_two : Fact (2 : ℕ+).Prime :=
  ⟨prime_two⟩

theorem prime_three : (3 : ℕ+).Prime :=
#print axioms prime_three
  Nat.prime_three

instance fact_prime_three : Fact (3 : ℕ+).Prime :=
  ⟨prime_three⟩

theorem prime_five : (5 : ℕ+).Prime :=
#print axioms prime_five
  Nat.prime_five

instance fact_prime_five : Fact (5 : ℕ+).Prime :=
  ⟨prime_five⟩

theorem dvd_prime {p m : ℕ+} (pp : p.Prime) : m ∣ p ↔ m = 1 ∨ m = p := by
#print axioms dvd_prime
  rw [PNat.dvd_iff]
  rw [Nat.dvd_prime pp]
  simp

theorem Prime.ne_one {p : ℕ+} : p.Prime → p ≠ 1 := by
#print axioms Prime.ne_one
  intro pp contra
  apply Nat.Prime.ne_one pp
  rw [PNat.coe_eq_one_iff]
  apply contra

@[simp]
theorem not_prime_one : ¬(1 : ℕ+).Prime :=
#print axioms not_prime_one
  Nat.not_prime_one

theorem Prime.not_dvd_one {p : ℕ+} : p.Prime → ¬p ∣ 1 := fun pp : p.Prime => by
#print axioms Prime.not_dvd_one
  rw [dvd_iff]
  apply Nat.Prime.not_dvd_one pp

theorem exists_prime_and_dvd {n : ℕ+} (hn : n ≠ 1) : ∃ p : ℕ+, p.Prime ∧ p ∣ n := by
#print axioms exists_prime_and_dvd
  obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (mt coe_eq_one_iff.mp hn)
  exists (⟨p, Nat.Prime.pos hp.left⟩ : ℕ+); rw [dvd_iff]; apply hp

end Prime

section Coprime

/-! ### Coprime numbers and gcd -/


/-- Two pnats are coprime if their gcd is 1. -/
def Coprime (m n : ℕ+) : Prop :=
  m.gcd n = 1

@[simp, norm_cast]
theorem coprime_coe {m n : ℕ+} : Nat.Coprime ↑m ↑n ↔ m.Coprime n := by
#print axioms coprime_coe
  unfold Nat.Coprime Coprime
  rw [← coe_inj]
  simp

theorem Coprime.mul {k m n : ℕ+} : m.Coprime k → n.Coprime k → (m * n).Coprime k := by
#print axioms Coprime.mul
  repeat rw [← coprime_coe]
  rw [mul_coe]
  apply Nat.Coprime.mul_left

theorem Coprime.mul_right {k m n : ℕ+} : k.Coprime m → k.Coprime n → k.Coprime (m * n) := by
#print axioms Coprime.mul_right
  repeat rw [← coprime_coe]
  rw [mul_coe]
  apply Nat.Coprime.mul_right

theorem gcd_comm {m n : ℕ+} : m.gcd n = n.gcd m := by
#print axioms gcd_comm
  apply eq
  simp only [gcd_coe]
  apply Nat.gcd_comm

theorem gcd_eq_left_iff_dvd {m n : ℕ+} : m.gcd n = m ↔ m ∣ n := by
#print axioms gcd_eq_left_iff_dvd
  rw [dvd_iff, ← Nat.gcd_eq_left_iff_dvd, ← coe_inj]
  simp

theorem gcd_eq_right_iff_dvd {m n : ℕ+} : n.gcd m = m ↔ m ∣ n := by
#print axioms gcd_eq_right_iff_dvd
  rw [gcd_comm]
  apply gcd_eq_left_iff_dvd

theorem Coprime.gcd_mul_left_cancel (m : ℕ+) {n k : ℕ+} :
#print axioms Coprime.gcd_mul_left_cancel
    k.Coprime n → (k * m).gcd n = m.gcd n := by
  intro h; apply eq; simp only [gcd_coe, mul_coe]
  apply Nat.Coprime.gcd_mul_left_cancel; simpa

theorem Coprime.gcd_mul_right_cancel (m : ℕ+) {n k : ℕ+} :
#print axioms Coprime.gcd_mul_right_cancel
    k.Coprime n → (m * k).gcd n = m.gcd n := by rw [mul_comm]; apply Coprime.gcd_mul_left_cancel

theorem Coprime.gcd_mul_left_cancel_right (m : ℕ+) {n k : ℕ+} :
#print axioms Coprime.gcd_mul_left_cancel_right
    k.Coprime m → m.gcd (k * n) = m.gcd n := by
  intro h; iterate 2 rw [gcd_comm]; symm
  apply Coprime.gcd_mul_left_cancel _ h

theorem Coprime.gcd_mul_right_cancel_right (m : ℕ+) {n k : ℕ+} :
#print axioms Coprime.gcd_mul_right_cancel_right
    k.Coprime m → m.gcd (n * k) = m.gcd n := by
  rw [mul_comm]
  apply Coprime.gcd_mul_left_cancel_right

@[simp]
theorem one_gcd {n : ℕ+} : gcd 1 n = 1 := by
#print axioms one_gcd
  rw [gcd_eq_left_iff_dvd]
  apply one_dvd

@[simp]
theorem gcd_one {n : ℕ+} : gcd n 1 = 1 := by
#print axioms gcd_one
  rw [gcd_comm]
  apply one_gcd

@[symm]
theorem Coprime.symm {m n : ℕ+} : m.Coprime n → n.Coprime m := by
#print axioms Coprime.symm
  unfold Coprime
  rw [gcd_comm]
  simp

@[simp]
theorem one_coprime {n : ℕ+} : (1 : ℕ+).Coprime n :=
#print axioms one_coprime
  one_gcd

@[simp]
theorem coprime_one {n : ℕ+} : n.Coprime 1 :=
#print axioms coprime_one
  Coprime.symm one_coprime

theorem Coprime.coprime_dvd_left {m k n : ℕ+} : m ∣ k → k.Coprime n → m.Coprime n := by
#print axioms Coprime.coprime_dvd_left
  rw [dvd_iff]
  repeat rw [← coprime_coe]
  apply Nat.Coprime.coprime_dvd_left

theorem Coprime.factor_eq_gcd_left {a b m n : ℕ+} (cop : m.Coprime n) (am : a ∣ m) (bn : b ∣ n) :
#print axioms Coprime.factor_eq_gcd_left
    a = (a * b).gcd m := by
  rw [← gcd_eq_left_iff_dvd] at am
  conv_lhs => rw [← am]
  rw [eq_comm]
  apply Coprime.gcd_mul_right_cancel a
  apply Coprime.coprime_dvd_left bn cop.symm

theorem Coprime.factor_eq_gcd_right {a b m n : ℕ+} (cop : m.Coprime n) (am : a ∣ m) (bn : b ∣ n) :
#print axioms Coprime.factor_eq_gcd_right
    a = (b * a).gcd m := by rw [mul_comm]; apply Coprime.factor_eq_gcd_left cop am bn

theorem Coprime.factor_eq_gcd_left_right {a b m n : ℕ+} (cop : m.Coprime n) (am : a ∣ m)
#print axioms Coprime.factor_eq_gcd_left_right
    (bn : b ∣ n) : a = m.gcd (a * b) := by rw [gcd_comm]; apply Coprime.factor_eq_gcd_left cop am bn

theorem Coprime.factor_eq_gcd_right_right {a b m n : ℕ+} (cop : m.Coprime n) (am : a ∣ m)
#print axioms Coprime.factor_eq_gcd_right_right
    (bn : b ∣ n) : a = m.gcd (b * a) := by
  rw [gcd_comm]
  apply Coprime.factor_eq_gcd_right cop am bn

theorem Coprime.gcd_mul (k : ℕ+) {m n : ℕ+} (h : m.Coprime n) :
#print axioms Coprime.gcd_mul
    k.gcd (m * n) = k.gcd m * k.gcd n := by
  rw [← coprime_coe] at h; apply eq
  simp only [gcd_coe, mul_coe]; apply Nat.Coprime.gcd_mul k h

@[deprecated (since := "2025-11-14")] alias ⟨_, gcd_eq_left⟩ := gcd_eq_left_iff_dvd

theorem Coprime.pow {m n : ℕ+} (k l : ℕ) (h : m.Coprime n) : (m ^ k : ℕ).Coprime (n ^ l) := by
#print axioms Coprime.pow
  rw [← coprime_coe] at *; apply Nat.Coprime.pow; apply h

end Coprime

end PNat

#print axioms coePNat
#print axioms coe_pnat_nat
#print axioms coe_pnat_injective
#print axioms coe_pnat_inj
#print axioms gcd
#print axioms lcm
#print axioms gcd_coe
#print axioms lcm_coe
#print axioms gcd_dvd_left
#print axioms gcd_dvd_right
#print axioms dvd_gcd
#print axioms dvd_lcm_left
#print axioms dvd_lcm_right
#print axioms lcm_dvd
#print axioms gcd_mul_lcm
#print axioms eq_one_of_lt_two
#print axioms Prime
#print axioms Prime.one_lt
#print axioms prime_two
#print axioms fact_prime_two
#print axioms prime_three
#print axioms fact_prime_three
#print axioms prime_five
#print axioms fact_prime_five
#print axioms dvd_prime
#print axioms Prime.ne_one
#print axioms not_prime_one
#print axioms Prime.not_dvd_one
#print axioms exists_prime_and_dvd
#print axioms Coprime
#print axioms coprime_coe
#print axioms Coprime.mul
#print axioms Coprime.mul_right
#print axioms gcd_comm
#print axioms gcd_eq_left_iff_dvd
#print axioms gcd_eq_right_iff_dvd
#print axioms Coprime.gcd_mul_left_cancel
#print axioms Coprime.gcd_mul_right_cancel
#print axioms Coprime.gcd_mul_left_cancel_right
#print axioms Coprime.gcd_mul_right_cancel_right
#print axioms one_gcd
#print axioms gcd_one
#print axioms Coprime.symm
#print axioms one_coprime
#print axioms coprime_one
#print axioms Coprime.coprime_dvd_left
#print axioms Coprime.factor_eq_gcd_left
#print axioms Coprime.factor_eq_gcd_right
#print axioms Coprime.factor_eq_gcd_left_right
#print axioms Coprime.factor_eq_gcd_right_right
#print axioms Coprime.gcd_mul
#print axioms Coprime.pow

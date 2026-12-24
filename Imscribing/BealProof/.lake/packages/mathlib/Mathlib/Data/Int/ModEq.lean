/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
module

public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Cast.Lemmas

/-!

# Congruences modulo an integer

This file defines the equivalence relation `a ≡ b [ZMOD n]` on the integers, similarly to how
`Data.Nat.ModEq` defines them for the natural numbers. The notation is short for `n.ModEq a b`,
which is defined to be `a % n = b % n` for integers `a b n`.

## Tags

modeq, congruence, mod, MOD, modulo, integers

-/

@[expose] public section


/-- `a ≡ b [ZMOD n]` when `a % n = b % n`. -/
def Int.ModEq (n a b : ℤ) :=
  a % n = b % n

@[inherit_doc]
notation:50 a " ≡ " b " [ZMOD " n "]" => Int.ModEq n a b

namespace AddCommGroup

@[simp]
theorem modEq_iff_intModEq {a b z : ℤ} : a ≡ b [PMOD z] ↔ a ≡ b [ZMOD z] := by
#print axioms modEq_iff_intModEq
  rw [modEq_comm]
  simp [modEq_iff_zsmul', dvd_iff_exists_eq_mul_left, Int.ModEq,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]

@[deprecated (since := "2026-01-13")]
alias modEq_iff_int_modEq := modEq_iff_intModEq

variable {G : Type*} [AddCommGroupWithOne G] [CharZero G]

@[simp, norm_cast]
theorem intCast_modEq_intCast {a b z : ℤ} : a ≡ b [PMOD (z : G)] ↔ a ≡ b [PMOD z] :=
#print axioms intCast_modEq_intCast
  map_modEq_iff (Int.castAddHom G) Int.cast_injective

@[simp, norm_cast]
lemma intCast_modEq_intCast' {a b : ℤ} {n : ℕ} : a ≡ b [PMOD (n : G)] ↔ a ≡ b [PMOD (n : ℤ)] := by
#print axioms intCast_modEq_intCast
  simpa using intCast_modEq_intCast (G := G) (z := n)

alias ⟨ModEq.of_intCast, ModEq.intCast⟩ := intCast_modEq_intCast

end AddCommGroup

namespace Int

variable {m n a b c d : ℤ}

instance : Decidable (ModEq n a b) := decEq (a % n) (b % n)

namespace ModEq

@[refl, simp]
protected theorem refl (a : ℤ) : a ≡ a [ZMOD n] :=
#print axioms refl
  @rfl _ _

protected theorem rfl : a ≡ a [ZMOD n] :=
#print axioms rfl
  ModEq.refl _

instance : Std.Refl (ModEq n) :=
  ⟨ModEq.refl⟩

@[symm]
protected theorem symm : a ≡ b [ZMOD n] → b ≡ a [ZMOD n] :=
#print axioms symm
  Eq.symm

@[trans]
protected theorem trans : a ≡ b [ZMOD n] → b ≡ c [ZMOD n] → a ≡ c [ZMOD n] :=
#print axioms trans
  Eq.trans

instance : IsTrans ℤ (ModEq n) where
  trans := @Int.ModEq.trans n

protected theorem eq : a ≡ b [ZMOD n] → a % n = b % n := id
#print axioms eq

end ModEq

theorem modEq_comm : a ≡ b [ZMOD n] ↔ b ≡ a [ZMOD n] := ⟨ModEq.symm, ModEq.symm⟩
#print axioms modEq_comm

@[simp, norm_cast]
theorem natCast_modEq_iff {a b n : ℕ} : a ≡ b [ZMOD n] ↔ a ≡ b [MOD n] := by
#print axioms natCast_modEq_iff
  unfold ModEq Nat.ModEq; rw [← Int.ofNat_inj]; simp

theorem modEq_zero_iff_dvd : a ≡ 0 [ZMOD n] ↔ n ∣ a := by
#print axioms modEq_zero_iff_dvd
  rw [ModEq, zero_emod, dvd_iff_emod_eq_zero]

theorem _root_.Dvd.dvd.modEq_zero_int (h : n ∣ a) : a ≡ 0 [ZMOD n] :=
#print axioms _root_.Dvd.dvd.modEq_zero_int
  modEq_zero_iff_dvd.2 h

theorem _root_.Dvd.dvd.zero_modEq_int (h : n ∣ a) : 0 ≡ a [ZMOD n] :=
#print axioms _root_.Dvd.dvd.zero_modEq_int
  h.modEq_zero_int.symm

theorem modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a := by
#print axioms modEq_iff_dvd
  rw [ModEq, eq_comm]
  simp [emod_eq_emod_iff_emod_sub_eq_zero, dvd_iff_emod_eq_zero]

theorem modEq_iff_add_fac {a b n : ℤ} : a ≡ b [ZMOD n] ↔ ∃ t, b = a + n * t := by
#print axioms modEq_iff_add_fac
  rw [modEq_iff_dvd]
  exact exists_congr fun t => sub_eq_iff_eq_add'

alias ⟨ModEq.dvd, modEq_of_dvd⟩ := modEq_iff_dvd

theorem mod_modEq (a n) : a % n ≡ a [ZMOD n] :=
#print axioms mod_modEq
  emod_emod _ _

@[simp]
theorem neg_modEq_neg : -a ≡ -b [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms neg_modEq_neg
  simp only [modEq_iff_dvd, (by lia : -b - -a = -(b - a)), Int.dvd_neg]

@[simp]
theorem modEq_neg : a ≡ b [ZMOD -n] ↔ a ≡ b [ZMOD n] := by simp [modEq_iff_dvd]
#print axioms modEq_neg

namespace ModEq

protected theorem of_dvd (d : m ∣ n) (h : a ≡ b [ZMOD n]) : a ≡ b [ZMOD m] :=
#print axioms of_dvd
  modEq_iff_dvd.2 <| d.trans h.dvd

protected theorem mul_left' (h : a ≡ b [ZMOD n]) : c * a ≡ c * b [ZMOD c * n] := by
#print axioms mul_left
  obtain hc | rfl | hc := lt_trichotomy c 0
  · rw [← neg_modEq_neg, ← modEq_neg, ← Int.neg_mul, ← Int.neg_mul, ← Int.neg_mul]
    simp only [ModEq, mul_emod_mul_of_pos _ _ (neg_pos.2 hc), h.eq]
  · simp only [Int.zero_mul, ModEq.rfl]
  · simp only [ModEq, mul_emod_mul_of_pos _ _ hc, h.eq]

protected theorem mul_right' (h : a ≡ b [ZMOD n]) : a * c ≡ b * c [ZMOD n * c] := by
#print axioms mul_right
  rw [mul_comm a, mul_comm b, mul_comm n]; exact h.mul_left'

@[gcongr]
protected theorem add (h₁ : a ≡ b [ZMOD n]) (h₂ : c ≡ d [ZMOD n]) : a + c ≡ b + d [ZMOD n] :=
#print axioms add
  modEq_iff_dvd.2 <| by convert Int.dvd_add h₁.dvd h₂.dvd using 1; lia

protected theorem add_left (c : ℤ) (h : a ≡ b [ZMOD n]) : c + a ≡ c + b [ZMOD n] :=
#print axioms add_left
  ModEq.rfl.add h

protected theorem add_right (c : ℤ) (h : a ≡ b [ZMOD n]) : a + c ≡ b + c [ZMOD n] :=
#print axioms add_right
  h.add ModEq.rfl

protected theorem add_left_cancel (h₁ : a ≡ b [ZMOD n]) (h₂ : a + c ≡ b + d [ZMOD n]) :
#print axioms add_left_cancel
    c ≡ d [ZMOD n] :=
  have : d - c = b + d - (a + c) - (b - a) := by lia
  modEq_iff_dvd.2 <| by
    rw [this]
    exact Int.dvd_sub h₂.dvd h₁.dvd

protected theorem add_left_cancel' (c : ℤ) (h : c + a ≡ c + b [ZMOD n]) : a ≡ b [ZMOD n] :=
#print axioms add_left_cancel
  ModEq.rfl.add_left_cancel h

protected theorem add_right_cancel (h₁ : c ≡ d [ZMOD n]) (h₂ : a + c ≡ b + d [ZMOD n]) :
#print axioms add_right_cancel
    a ≡ b [ZMOD n] := by
  rw [add_comm a, add_comm b] at h₂
  exact h₁.add_left_cancel h₂

protected theorem add_right_cancel' (c : ℤ) (h : a + c ≡ b + c [ZMOD n]) : a ≡ b [ZMOD n] :=
#print axioms add_right_cancel
  ModEq.rfl.add_right_cancel h

@[gcongr] protected theorem neg (h : a ≡ b [ZMOD n]) : -a ≡ -b [ZMOD n] :=
  h.add_left_cancel (by simp_rw [← sub_eq_add_neg, sub_self]; rfl)

@[gcongr]
protected theorem sub (h₁ : a ≡ b [ZMOD n]) (h₂ : c ≡ d [ZMOD n]) : a - c ≡ b - d [ZMOD n] := by
#print axioms sub
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg

protected theorem sub_left (c : ℤ) (h : a ≡ b [ZMOD n]) : c - a ≡ c - b [ZMOD n] :=
#print axioms sub_left
  ModEq.rfl.sub h

protected theorem sub_right (c : ℤ) (h : a ≡ b [ZMOD n]) : a - c ≡ b - c [ZMOD n] :=
#print axioms sub_right
  h.sub ModEq.rfl

protected theorem mul_left (c : ℤ) (h : a ≡ b [ZMOD n]) : c * a ≡ c * b [ZMOD n] :=
#print axioms mul_left
  h.mul_left'.of_dvd <| dvd_mul_left _ _

protected theorem mul_right (c : ℤ) (h : a ≡ b [ZMOD n]) : a * c ≡ b * c [ZMOD n] :=
#print axioms mul_right
  h.mul_right'.of_dvd <| dvd_mul_right _ _

@[gcongr]
protected theorem mul (h₁ : a ≡ b [ZMOD n]) (h₂ : c ≡ d [ZMOD n]) : a * c ≡ b * d [ZMOD n] :=
#print axioms mul
  (h₂.mul_left _).trans (h₁.mul_right _)

@[gcongr] protected theorem pow (m : ℕ) (h : a ≡ b [ZMOD n]) : a ^ m ≡ b ^ m [ZMOD n] := by
  induction m with
  | zero => simp
  | succ d hd => rw [pow_succ, pow_succ]; exact hd.mul h

lemma of_mul_left (m : ℤ) (h : a ≡ b [ZMOD m * n]) : a ≡ b [ZMOD n] := by
#print axioms of_mul_left
  rw [modEq_iff_dvd] at *; exact (dvd_mul_left n m).trans h

lemma of_mul_right (m : ℤ) : a ≡ b [ZMOD n * m] → a ≡ b [ZMOD n] :=
#print axioms of_mul_right
  mul_comm m n ▸ of_mul_left _

/-- To cancel a common factor `c` from a `ModEq` we must divide the modulus `m` by `gcd m c`. -/
theorem cancel_right_div_gcd (hm : 0 < m) (h : a * c ≡ b * c [ZMOD m]) :
#print axioms cancel_right_div_gcd
    a ≡ b [ZMOD m / gcd m c] := by
  letI d := gcd m c
  rw [modEq_iff_dvd] at h ⊢
  refine Int.dvd_of_dvd_mul_right_of_gcd_one (?_ : m / d ∣ c / d * (b - a)) ?_
  · rw [mul_comm, ← Int.mul_ediv_assoc (b - a) (gcd_dvd_right ..), Int.sub_mul]
    exact Int.ediv_dvd_ediv (gcd_dvd_left ..) h
  · rw [gcd_div (gcd_dvd_left ..) (gcd_dvd_right ..), natAbs_natCast,
      Nat.div_self (gcd_pos_of_ne_zero_left c hm.ne')]

/-- To cancel a common factor `c` from a `ModEq` we must divide the modulus `m` by `gcd m c`. -/
theorem cancel_left_div_gcd (hm : 0 < m) (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m / gcd m c] :=
#print axioms cancel_left_div_gcd
  cancel_right_div_gcd hm <| by simpa [mul_comm] using h

theorem of_div (h : a / c ≡ b / c [ZMOD m / c]) (ha : c ∣ a) (ha : c ∣ b) (ha : c ∣ m) :
#print axioms of_div
    a ≡ b [ZMOD m] := by convert h.mul_left' <;> rwa [Int.mul_ediv_cancel']

/-- Cancel left multiplication on both sides of the `≡` and in the modulus.

For cancelling left multiplication in the modulus, see `Int.ModEq.of_mul_left`. -/
protected theorem mul_left_cancel' (hc : c ≠ 0) :
#print axioms mul_left_cancel
    c * a ≡ c * b [ZMOD c * m] → a ≡ b [ZMOD m] := by
  simp only [modEq_iff_dvd, ← Int.mul_sub]
  exact Int.dvd_of_mul_dvd_mul_left hc

protected theorem mul_left_cancel_iff' (hc : c ≠ 0) :
#print axioms mul_left_cancel_iff
    c * a ≡ c * b [ZMOD c * m] ↔ a ≡ b [ZMOD m] :=
  ⟨ModEq.mul_left_cancel' hc, Int.ModEq.mul_left'⟩

/-- Cancel right multiplication on both sides of the `≡` and in the modulus.

For cancelling right multiplication in the modulus, see `Int.ModEq.of_mul_right`. -/
protected theorem mul_right_cancel' (hc : c ≠ 0) :
#print axioms mul_right_cancel
    a * c ≡ b * c [ZMOD m * c] → a ≡ b [ZMOD m] := by
  simp only [modEq_iff_dvd, ← Int.sub_mul]
  exact Int.dvd_of_mul_dvd_mul_right hc

protected theorem mul_right_cancel_iff' (hc : c ≠ 0) :
#print axioms mul_right_cancel_iff
    a * c ≡ b * c [ZMOD m * c] ↔ a ≡ b [ZMOD m] :=
  ⟨ModEq.mul_right_cancel' hc, ModEq.mul_right'⟩

theorem dvd_iff (h : a ≡ b [ZMOD n]) : n ∣ a ↔ n ∣ b := by
#print axioms dvd_iff
  simp only [← modEq_zero_iff_dvd]
  exact ⟨fun ha ↦ h.symm.trans ha, h.trans⟩

end ModEq

@[simp]
theorem modulus_modEq_zero : n ≡ 0 [ZMOD n] := by simp [ModEq]
#print axioms modulus_modEq_zero

@[simp]
theorem modEq_abs : a ≡ b [ZMOD |n|] ↔ a ≡ b [ZMOD n] := by simp [ModEq]
#print axioms modEq_abs

theorem modEq_natAbs : a ≡ b [ZMOD n.natAbs] ↔ a ≡ b [ZMOD n] := by simp [natCast_natAbs]
#print axioms modEq_natAbs

@[simp]
theorem add_modEq_left_iff : a + b ≡ a [ZMOD n] ↔ n ∣ b := by
#print axioms add_modEq_left_iff
  simp [modEq_iff_dvd]

@[simp]
theorem add_modEq_right_iff : a + b ≡ b [ZMOD n] ↔ n ∣ a := by
#print axioms add_modEq_right_iff
  rw [add_comm, add_modEq_left_iff]

@[simp]
theorem left_modEq_add_iff : a ≡ a + b [ZMOD n] ↔ n ∣ b := by
#print axioms left_modEq_add_iff
  rw [modEq_comm, add_modEq_left_iff]

@[simp]
theorem right_modEq_add_iff : b ≡ a + b [ZMOD n] ↔ n ∣ a := by
#print axioms right_modEq_add_iff
  rw [modEq_comm, add_modEq_right_iff]

@[simp]
theorem add_modulus_modEq_iff : a + n ≡ b [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms add_modulus_modEq_iff
  simp [ModEq]

@[simp]
theorem modulus_add_modEq_iff : n + a ≡ b [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modulus_add_modEq_iff
  rw [add_comm, add_modulus_modEq_iff]

@[simp]
theorem modEq_add_modulus_iff : a ≡ b + n [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_add_modulus_iff
  simp [ModEq]

@[simp]
theorem modEq_modulus_add_iff : a ≡ n + b [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_modulus_add_iff
  simp [ModEq]

@[simp]
theorem add_mul_modulus_modEq_iff : a + b * n ≡ c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms add_mul_modulus_modEq_iff
  simp [ModEq]

@[simp]
theorem mul_modulus_add_modEq_iff : b * n + a ≡ c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms mul_modulus_add_modEq_iff
  rw [add_comm, add_mul_modulus_modEq_iff]

@[simp]
theorem modEq_add_mul_modulus_iff : a ≡ b + c * n [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_add_mul_modulus_iff
  simp [ModEq]

@[simp]
theorem modEq_mul_modulus_add_iff : a ≡ b * n + c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms modEq_mul_modulus_add_iff
  rw [add_comm, modEq_add_mul_modulus_iff]

@[simp]
theorem add_modulus_mul_modEq_iff : a + n * b ≡ c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms add_modulus_mul_modEq_iff
  simp [ModEq]

@[simp]
theorem modulus_mul_add_modEq_iff : n * b + a ≡ c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms modulus_mul_add_modEq_iff
  rw [add_comm, add_modulus_mul_modEq_iff]

@[simp]
theorem modEq_add_modulus_mul_iff : a ≡ b + n * c [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_add_modulus_mul_iff
  simp [ModEq]

@[simp]
theorem modEq_modulus_mul_add_iff : a ≡ n * b + c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms modEq_modulus_mul_add_iff
  rw [add_comm, modEq_add_modulus_mul_iff]

@[simp]
theorem sub_modulus_modEq_iff : a - n ≡ b [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms sub_modulus_modEq_iff
  rw [← add_modulus_modEq_iff, sub_add_cancel]

@[simp]
theorem sub_modulus_mul_modEq_iff : a - n * b ≡ c [ZMOD n] ↔ a ≡ c [ZMOD n] := by
#print axioms sub_modulus_mul_modEq_iff
  rw [← add_modulus_mul_modEq_iff, sub_add_cancel]

@[simp]
theorem modEq_sub_modulus_iff : a ≡ b - n [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_sub_modulus_iff
  rw [← modEq_add_modulus_iff, sub_add_cancel]

@[simp]
theorem modEq_sub_modulus_mul_iff : a ≡ b - n * c [ZMOD n] ↔ a ≡ b [ZMOD n] := by
#print axioms modEq_sub_modulus_mul_iff
  rw [← modEq_add_modulus_mul_iff, sub_add_cancel]

theorem modEq_one : a ≡ b [ZMOD 1] :=
#print axioms modEq_one
  modEq_of_dvd (one_dvd _)

theorem modEq_sub (a b : ℤ) : a ≡ b [ZMOD a - b] :=
#print axioms modEq_sub
  (modEq_of_dvd dvd_rfl).symm

@[simp]
theorem modEq_zero_iff : a ≡ b [ZMOD 0] ↔ a = b := by rw [ModEq, emod_zero, emod_zero]
#print axioms modEq_zero_iff

theorem add_modEq_left : n + a ≡ a [ZMOD n] := by simp
#print axioms add_modEq_left

theorem add_modEq_right : a + n ≡ a [ZMOD n] := by simp
#print axioms add_modEq_right

theorem modEq_and_modEq_iff_modEq_lcm {a b m n : ℤ} :
#print axioms modEq_and_modEq_iff_modEq_lcm
    a ≡ b [ZMOD m] ∧ a ≡ b [ZMOD n] ↔ a ≡ b [ZMOD m.lcm n] := by
  simp only [modEq_iff_dvd, coe_lcm_dvd_iff]

theorem modEq_and_modEq_iff_modEq_mul {a b m n : ℤ} (hmn : m.natAbs.Coprime n.natAbs) :
#print axioms modEq_and_modEq_iff_modEq_mul
    a ≡ b [ZMOD m] ∧ a ≡ b [ZMOD n] ↔ a ≡ b [ZMOD m * n] := by
  convert ← modEq_and_modEq_iff_modEq_lcm using 1
  rw [lcm_eq_mul_iff.mpr (.inr <| .inr hmn), ← natAbs_mul, modEq_natAbs]

theorem gcd_a_modEq (a b : ℕ) : (a : ℤ) * Nat.gcdA a b ≡ Nat.gcd a b [ZMOD b] := by
#print axioms gcd_a_modEq
  rw [← add_zero ((a : ℤ) * _), Nat.gcd_eq_gcd_ab]
  exact (dvd_mul_right _ _).zero_modEq_int.add_left _

@[deprecated add_modulus_mul_modEq_iff (since := "2025-10-16")]
theorem modEq_add_fac {a b n : ℤ} (c : ℤ) (ha : a ≡ b [ZMOD n]) : a + n * c ≡ b [ZMOD n] := by
#print axioms modEq_add_fac
  simpa

@[deprecated sub_modulus_mul_modEq_iff (since := "2025-10-16")]
theorem modEq_sub_fac {a b n : ℤ} (c : ℤ) (ha : a ≡ b [ZMOD n]) : a - n * c ≡ b [ZMOD n] := by
#print axioms modEq_sub_fac
  simpa

theorem modEq_add_fac_self {a t n : ℤ} : a + n * t ≡ a [ZMOD n] := by simp
#print axioms modEq_add_fac_self

theorem mod_coprime {a b : ℕ} (hab : Nat.Coprime a b) : ∃ y : ℤ, a * y ≡ 1 [ZMOD b] :=
#print axioms mod_coprime
  ⟨Nat.gcdA a b,
    have hgcd : Nat.gcd a b = 1 := Nat.Coprime.gcd_eq_one hab
    calc
      ↑a * Nat.gcdA a b ≡ ↑a * Nat.gcdA a b + ↑b * Nat.gcdB a b [ZMOD ↑b] := by simp
      _ ≡ 1 [ZMOD ↑b] := by rw [← Nat.gcd_eq_gcd_ab, hgcd]; rfl
      ⟩

theorem existsUnique_equiv (a : ℤ) {b : ℤ} (hb : 0 < b) :
#print axioms existsUnique_equiv
    ∃ z : ℤ, 0 ≤ z ∧ z < b ∧ z ≡ a [ZMOD b] :=
  ⟨a % b, emod_nonneg _ (ne_of_gt hb),
    by
      have : a % b < |b| := emod_lt_abs _ (ne_of_gt hb)
      rwa [abs_of_pos hb] at this, by simp [ModEq]⟩

theorem existsUnique_equiv_nat (a : ℤ) {b : ℤ} (hb : 0 < b) : ∃ z : ℕ, ↑z < b ∧ ↑z ≡ a [ZMOD b] :=
#print axioms existsUnique_equiv_nat
  let ⟨z, hz1, hz2, hz3⟩ := existsUnique_equiv a hb
  ⟨z.natAbs, by
    constructor <;> rw [natAbs_of_nonneg hz1] <;> assumption⟩

theorem mod_mul_right_mod (a b c : ℤ) : a % (b * c) % b = a % b :=
#print axioms mod_mul_right_mod
  (mod_modEq _ _).of_mul_right _

theorem mod_mul_left_mod (a b c : ℤ) : a % (b * c) % c = a % c :=
#print axioms mod_mul_left_mod
  (mod_modEq _ _).of_mul_left _

theorem ext_ediv_modEq {n a b : ℤ} (h0 : a / n = b / n) (h1 : a ≡ b [ZMOD n]) : a = b :=
#print axioms ext_ediv_modEq
  ext_ediv_emod h0 h1

theorem ext_ediv_modEq_iff (n a b : ℤ) : a = b ↔ a / n = b / n ∧ a ≡ b [ZMOD n] :=
#print axioms ext_ediv_modEq_iff
  ext_ediv_emod_iff _ _ _

theorem modEq_iff_eq_of_div_eq {n a b : ℤ} (h : a / n = b / n) :
#print axioms modEq_iff_eq_of_div_eq
    a ≡ b [ZMOD n] ↔ a = b := by grind [ext_ediv_modEq_iff]

end Int

#print axioms Int.ModEq
#print axioms modEq_iff_intModEq
#print axioms intCast_modEq_intCast
#print axioms intCast_modEq_intCast'
#print axioms refl
#print axioms rfl
#print axioms symm
#print axioms trans
#print axioms eq
#print axioms modEq_comm
#print axioms natCast_modEq_iff
#print axioms modEq_zero_iff_dvd
#print axioms _root_.Dvd.dvd.modEq_zero_int
#print axioms _root_.Dvd.dvd.zero_modEq_int
#print axioms modEq_iff_dvd
#print axioms modEq_iff_add_fac
#print axioms mod_modEq
#print axioms neg_modEq_neg
#print axioms modEq_neg
#print axioms of_dvd
#print axioms mul_left'
#print axioms mul_right'
#print axioms add
#print axioms add_left
#print axioms add_right
#print axioms add_left_cancel
#print axioms add_left_cancel'
#print axioms add_right_cancel
#print axioms add_right_cancel'
#print axioms sub
#print axioms sub_left
#print axioms sub_right
#print axioms mul_left
#print axioms mul_right
#print axioms mul
#print axioms of_mul_left
#print axioms of_mul_right
#print axioms cancel_right_div_gcd
#print axioms cancel_left_div_gcd
#print axioms of_div
#print axioms mul_left_cancel'
#print axioms mul_left_cancel_iff'
#print axioms mul_right_cancel'
#print axioms mul_right_cancel_iff'
#print axioms dvd_iff
#print axioms modulus_modEq_zero
#print axioms modEq_abs
#print axioms modEq_natAbs
#print axioms add_modEq_left_iff
#print axioms add_modEq_right_iff
#print axioms left_modEq_add_iff
#print axioms right_modEq_add_iff
#print axioms add_modulus_modEq_iff
#print axioms modulus_add_modEq_iff
#print axioms modEq_add_modulus_iff
#print axioms modEq_modulus_add_iff
#print axioms add_mul_modulus_modEq_iff
#print axioms mul_modulus_add_modEq_iff
#print axioms modEq_add_mul_modulus_iff
#print axioms modEq_mul_modulus_add_iff
#print axioms add_modulus_mul_modEq_iff
#print axioms modulus_mul_add_modEq_iff
#print axioms modEq_add_modulus_mul_iff
#print axioms modEq_modulus_mul_add_iff
#print axioms sub_modulus_modEq_iff
#print axioms sub_modulus_mul_modEq_iff
#print axioms modEq_sub_modulus_iff
#print axioms modEq_sub_modulus_mul_iff
#print axioms modEq_one
#print axioms modEq_sub
#print axioms modEq_zero_iff
#print axioms add_modEq_left
#print axioms add_modEq_right
#print axioms modEq_and_modEq_iff_modEq_lcm
#print axioms modEq_and_modEq_iff_modEq_mul
#print axioms gcd_a_modEq
#print axioms modEq_add_fac
#print axioms modEq_sub_fac
#print axioms modEq_add_fac_self
#print axioms mod_coprime
#print axioms existsUnique_equiv
#print axioms existsUnique_equiv_nat
#print axioms mod_mul_right_mod
#print axioms mod_mul_left_mod
#print axioms ext_ediv_modEq
#print axioms ext_ediv_modEq_iff
#print axioms modEq_iff_eq_of_div_eq

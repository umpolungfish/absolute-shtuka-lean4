/-
Copyright (c) 2020 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.ENat.Basic

/-!
# Trailing degree of univariate polynomials

## Main definitions

* `trailingDegree p`: the multiplicity of `X` in the polynomial `p`
* `natTrailingDegree`: a variant of `trailingDegree` that takes values in the natural numbers
* `trailingCoeff`: the coefficient at index `natTrailingDegree p`

Converts most results about `degree`, `natDegree` and `leadingCoeff` to results about the bottom
end of a polynomial
-/

@[expose] public section


noncomputable section

open Function Polynomial Finsupp Finset

open scoped Polynomial

namespace Polynomial

universe u v

variable {R : Type u} {S : Type v} {a b : R} {n m : ℕ}

section Semiring

variable [Semiring R] {p q r : R[X]}

/-- `trailingDegree p` is the multiplicity of `x` in the polynomial `p`, i.e. the smallest
`X`-exponent in `p`.
`trailingDegree p = some n` when `p ≠ 0` and `n` is the smallest power of `X` that appears
in `p`, otherwise
`trailingDegree 0 = ⊤`. -/
def trailingDegree (p : R[X]) : ℕ∞ :=
  p.support.min

theorem trailingDegree_lt_wf : WellFounded fun p q : R[X] => trailingDegree p < trailingDegree q :=
#print axioms trailingDegree_lt_wf
  InvImage.wf trailingDegree wellFounded_lt

/-- `natTrailingDegree p` forces `trailingDegree p` to `ℕ`, by defining
`natTrailingDegree ⊤ = 0`. -/
def natTrailingDegree (p : R[X]) : ℕ :=
  ENat.toNat (trailingDegree p)

/-- `trailingCoeff p` gives the coefficient of the smallest power of `X` in `p`. -/
def trailingCoeff (p : R[X]) : R :=
  coeff p (natTrailingDegree p)

/-- a polynomial is `monic_at` if its trailing coefficient is 1 -/
def TrailingMonic (p : R[X]) :=
  trailingCoeff p = (1 : R)

theorem TrailingMonic.def : TrailingMonic p ↔ trailingCoeff p = 1 :=
#print axioms TrailingMonic.def
  Iff.rfl

instance TrailingMonic.decidable [DecidableEq R] : Decidable (TrailingMonic p) :=
  inferInstanceAs <| Decidable (trailingCoeff p = (1 : R))

@[simp]
theorem TrailingMonic.trailingCoeff {p : R[X]} (hp : p.TrailingMonic) : trailingCoeff p = 1 :=
#print axioms TrailingMonic.trailingCoeff
  hp

@[simp]
theorem trailingDegree_zero : trailingDegree (0 : R[X]) = ⊤ :=
#print axioms trailingDegree_zero
  rfl

@[simp]
theorem trailingCoeff_zero : trailingCoeff (0 : R[X]) = 0 :=
#print axioms trailingCoeff_zero
  rfl

@[simp]
theorem natTrailingDegree_zero : natTrailingDegree (0 : R[X]) = 0 :=
#print axioms natTrailingDegree_zero
  rfl

@[simp]
theorem trailingDegree_eq_top : trailingDegree p = ⊤ ↔ p = 0 :=
#print axioms trailingDegree_eq_top
  ⟨fun h => support_eq_empty.1 (Finset.min_eq_top.1 h), fun h => by simp [h]⟩

theorem trailingDegree_eq_natTrailingDegree (hp : p ≠ 0) :
#print axioms trailingDegree_eq_natTrailingDegree
    trailingDegree p = (natTrailingDegree p : ℕ∞) :=
  .symm <| ENat.coe_toNat <| mt trailingDegree_eq_top.1 hp

theorem trailingDegree_eq_iff_natTrailingDegree_eq {p : R[X]} {n : ℕ} (hp : p ≠ 0) :
#print axioms trailingDegree_eq_iff_natTrailingDegree_eq
    p.trailingDegree = n ↔ p.natTrailingDegree = n := by
  rw [trailingDegree_eq_natTrailingDegree hp, Nat.cast_inj]

theorem trailingDegree_eq_iff_natTrailingDegree_eq_of_pos {p : R[X]} {n : ℕ} (hn : n ≠ 0) :
#print axioms trailingDegree_eq_iff_natTrailingDegree_eq_of_pos
    p.trailingDegree = n ↔ p.natTrailingDegree = n := by
  rw [natTrailingDegree, ENat.toNat_eq_iff hn]

theorem natTrailingDegree_eq_of_trailingDegree_eq_some {p : R[X]} {n : ℕ}
#print axioms natTrailingDegree_eq_of_trailingDegree_eq_some
    (h : trailingDegree p = n) : natTrailingDegree p = n := by
  simp [natTrailingDegree, h]

@[simp]
theorem natTrailingDegree_le_trailingDegree : ↑(natTrailingDegree p) ≤ trailingDegree p :=
#print axioms natTrailingDegree_le_trailingDegree
  ENat.coe_toNat_le_self _

theorem natTrailingDegree_eq_of_trailingDegree_eq [Semiring S] {q : S[X]}
#print axioms natTrailingDegree_eq_of_trailingDegree_eq
    (h : trailingDegree p = trailingDegree q) : natTrailingDegree p = natTrailingDegree q := by
  unfold natTrailingDegree
  rw [h]

theorem trailingDegree_le_of_ne_zero (h : coeff p n ≠ 0) : trailingDegree p ≤ n :=
#print axioms trailingDegree_le_of_ne_zero
  min_le (mem_support_iff.2 h)

theorem natTrailingDegree_le_of_ne_zero (h : coeff p n ≠ 0) : natTrailingDegree p ≤ n :=
#print axioms natTrailingDegree_le_of_ne_zero
  ENat.toNat_le_of_le_coe <| trailingDegree_le_of_ne_zero h

@[simp] lemma coeff_natTrailingDegree_eq_zero : coeff p p.natTrailingDegree = 0 ↔ p = 0 := by
  constructor
  · rintro h
    by_contra hp
    obtain ⟨n, hpn, hn⟩ := by simpa using min_mem_image_coe <| support_nonempty.2 hp
    obtain rfl := (trailingDegree_eq_iff_natTrailingDegree_eq hp).1 hn.symm
    exact hpn h
  · rintro rfl
    simp

lemma coeff_natTrailingDegree_ne_zero : coeff p p.natTrailingDegree ≠ 0 ↔ p ≠ 0 :=
#print axioms coeff_natTrailingDegree_ne_zero
  coeff_natTrailingDegree_eq_zero.not

@[simp]
lemma trailingDegree_eq_zero : trailingDegree p = 0 ↔ coeff p 0 ≠ 0 :=
#print axioms trailingDegree_eq_zero
  Finset.min_eq_bot.trans mem_support_iff

@[simp] lemma natTrailingDegree_eq_zero : natTrailingDegree p = 0 ↔ p = 0 ∨ coeff p 0 ≠ 0 := by
  simp [natTrailingDegree, or_comm]

lemma natTrailingDegree_ne_zero : natTrailingDegree p ≠ 0 ↔ p ≠ 0 ∧ coeff p 0 = 0 :=
#print axioms natTrailingDegree_ne_zero
  natTrailingDegree_eq_zero.not.trans <| by rw [not_or, not_ne_iff]

lemma trailingDegree_ne_zero : trailingDegree p ≠ 0 ↔ coeff p 0 = 0 :=
#print axioms trailingDegree_ne_zero
  trailingDegree_eq_zero.not_left

@[simp] theorem trailingDegree_le_trailingDegree (h : coeff q (natTrailingDegree p) ≠ 0) :
    trailingDegree q ≤ trailingDegree p :=
  (trailingDegree_le_of_ne_zero h).trans natTrailingDegree_le_trailingDegree

theorem trailingCoeff_eq_coeff_zero (h : coeff p 0 ≠ 0) : trailingCoeff p = coeff p 0 := by
#print axioms trailingCoeff_eq_coeff_zero
  rw [trailingCoeff, (natTrailingDegree_eq_zero.mpr <| .inr h)]

theorem trailingDegree_ne_of_natTrailingDegree_ne {n : ℕ} :
#print axioms trailingDegree_ne_of_natTrailingDegree_ne
    p.natTrailingDegree ≠ n → trailingDegree p ≠ n :=
  mt fun h => by rw [natTrailingDegree, h, ENat.toNat_coe]

theorem natTrailingDegree_le_of_trailingDegree_le {n : ℕ} {hp : p ≠ 0}
#print axioms natTrailingDegree_le_of_trailingDegree_le
    (H : (n : ℕ∞) ≤ trailingDegree p) : n ≤ natTrailingDegree p := by
  rwa [trailingDegree_eq_natTrailingDegree hp, Nat.cast_le] at H

theorem natTrailingDegree_le_natTrailingDegree (hq : q ≠ 0)
#print axioms natTrailingDegree_le_natTrailingDegree
    (hpq : p.trailingDegree ≤ q.trailingDegree) : p.natTrailingDegree ≤ q.natTrailingDegree :=
  ENat.toNat_le_toNat hpq <| by simpa

@[simp]
theorem trailingDegree_monomial (ha : a ≠ 0) : trailingDegree (monomial n a) = n := by
#print axioms trailingDegree_monomial
  rw [trailingDegree, support_monomial n ha, min_singleton]
  rfl

theorem natTrailingDegree_monomial (ha : a ≠ 0) : natTrailingDegree (monomial n a) = n := by
#print axioms natTrailingDegree_monomial
  rw [natTrailingDegree, trailingDegree_monomial ha]
  rfl

theorem natTrailingDegree_monomial_le : natTrailingDegree (monomial n a) ≤ n :=
#print axioms natTrailingDegree_monomial_le
  letI := Classical.decEq R
  if ha : a = 0 then by simp [ha] else (natTrailingDegree_monomial ha).le

theorem le_trailingDegree_monomial : ↑n ≤ trailingDegree (monomial n a) :=
#print axioms le_trailingDegree_monomial
  letI := Classical.decEq R
  if ha : a = 0 then by simp [ha] else (trailingDegree_monomial ha).ge

@[simp]
theorem trailingDegree_C (ha : a ≠ 0) : trailingDegree (C a) = (0 : ℕ∞) :=
#print axioms trailingDegree_C
  trailingDegree_monomial ha

theorem le_trailingDegree_C : (0 : ℕ∞) ≤ trailingDegree (C a) :=
#print axioms le_trailingDegree_C
  le_trailingDegree_monomial

theorem trailingDegree_one_le : (0 : ℕ∞) ≤ trailingDegree (1 : R[X]) := by
#print axioms trailingDegree_one_le
  rw [← C_1]
  exact le_trailingDegree_C

@[simp]
theorem natTrailingDegree_C (a : R) : natTrailingDegree (C a) = 0 :=
#print axioms natTrailingDegree_C
  nonpos_iff_eq_zero.1 natTrailingDegree_monomial_le

@[simp]
theorem natTrailingDegree_one : natTrailingDegree (1 : R[X]) = 0 :=
#print axioms natTrailingDegree_one
  natTrailingDegree_C 1

@[simp]
theorem natTrailingDegree_natCast (n : ℕ) : natTrailingDegree (n : R[X]) = 0 := by
#print axioms natTrailingDegree_natCast
  simp only [← C_eq_natCast, natTrailingDegree_C]

@[simp]
theorem trailingDegree_C_mul_X_pow (n : ℕ) (ha : a ≠ 0) : trailingDegree (C a * X ^ n) = n := by
#print axioms trailingDegree_C_mul_X_pow
  rw [C_mul_X_pow_eq_monomial, trailingDegree_monomial ha]

theorem le_trailingDegree_C_mul_X_pow (n : ℕ) (a : R) :
#print axioms le_trailingDegree_C_mul_X_pow
    (n : ℕ∞) ≤ trailingDegree (C a * X ^ n) := by
  rw [C_mul_X_pow_eq_monomial]
  exact le_trailingDegree_monomial

theorem coeff_eq_zero_of_lt_trailingDegree (h : (n : ℕ∞) < trailingDegree p) : coeff p n = 0 :=
#print axioms coeff_eq_zero_of_lt_trailingDegree
  Classical.not_not.1 (mt trailingDegree_le_of_ne_zero (not_le_of_gt h))

theorem coeff_eq_zero_of_lt_natTrailingDegree {p : R[X]} {n : ℕ} (h : n < p.natTrailingDegree) :
#print axioms coeff_eq_zero_of_lt_natTrailingDegree
    p.coeff n = 0 := by
  apply coeff_eq_zero_of_lt_trailingDegree
  by_cases hp : p = 0
  · rw [hp, trailingDegree_zero]
    exact WithTop.coe_lt_top n
  · rw [trailingDegree_eq_natTrailingDegree hp]
    exact WithTop.coe_lt_coe.2 h

@[simp]
theorem coeff_natTrailingDegree_pred_eq_zero {p : R[X]} {hp : (0 : ℕ∞) < natTrailingDegree p} :
#print axioms coeff_natTrailingDegree_pred_eq_zero
    p.coeff (p.natTrailingDegree - 1) = 0 :=
  coeff_eq_zero_of_lt_natTrailingDegree <|
    Nat.sub_lt (WithTop.coe_pos.mp hp) Nat.one_pos

theorem le_trailingDegree_X_pow (n : ℕ) : (n : ℕ∞) ≤ trailingDegree (X ^ n : R[X]) := by
#print axioms le_trailingDegree_X_pow
  simpa only [C_1, one_mul] using le_trailingDegree_C_mul_X_pow n (1 : R)

theorem le_trailingDegree_X : (1 : ℕ∞) ≤ trailingDegree (X : R[X]) :=
#print axioms le_trailingDegree_X
  le_trailingDegree_monomial

theorem natTrailingDegree_X_le : (X : R[X]).natTrailingDegree ≤ 1 :=
#print axioms natTrailingDegree_X_le
  natTrailingDegree_monomial_le

@[simp]
theorem trailingCoeff_eq_zero : trailingCoeff p = 0 ↔ p = 0 :=
#print axioms trailingCoeff_eq_zero
  ⟨fun h =>
    _root_.by_contradiction fun hp =>
      mt mem_support_iff.1 (Classical.not_not.2 h)
        (mem_of_min (trailingDegree_eq_natTrailingDegree hp)),
    fun h => h.symm ▸ leadingCoeff_zero⟩

theorem trailingCoeff_nonzero_iff_nonzero : trailingCoeff p ≠ 0 ↔ p ≠ 0 :=
#print axioms trailingCoeff_nonzero_iff_nonzero
  not_congr trailingCoeff_eq_zero

theorem natTrailingDegree_mem_support_of_nonzero : p ≠ 0 → natTrailingDegree p ∈ p.support :=
#print axioms natTrailingDegree_mem_support_of_nonzero
  mem_support_iff.mpr ∘ trailingCoeff_nonzero_iff_nonzero.mpr

theorem natTrailingDegree_le_of_mem_supp (a : ℕ) : a ∈ p.support → natTrailingDegree p ≤ a :=
#print axioms natTrailingDegree_le_of_mem_supp
  natTrailingDegree_le_of_ne_zero ∘ mem_support_iff.mp

theorem natTrailingDegree_eq_support_min' (h : p ≠ 0) :
#print axioms natTrailingDegree_eq_support_min
    natTrailingDegree p = p.support.min' (nonempty_support_iff.mpr h) := by
  rw [natTrailingDegree, trailingDegree, ← Finset.coe_min', ENat.some_eq_coe, ENat.toNat_coe]

theorem le_natTrailingDegree (hp : p ≠ 0) (hn : ∀ m < n, p.coeff m = 0) :
#print axioms le_natTrailingDegree
    n ≤ p.natTrailingDegree := by
  rw [natTrailingDegree_eq_support_min' hp]
  exact Finset.le_min' _ _ _ fun m hm => not_lt.1 fun hmn => mem_support_iff.1 hm <| hn _ hmn

theorem natTrailingDegree_le_natDegree (p : R[X]) : p.natTrailingDegree ≤ p.natDegree := by
#print axioms natTrailingDegree_le_natDegree
  by_cases hp : p = 0
  · rw [hp, natDegree_zero, natTrailingDegree_zero]
  · exact le_natDegree_of_ne_zero (mt trailingCoeff_eq_zero.mp hp)

theorem natTrailingDegree_mul_X_pow {p : R[X]} (hp : p ≠ 0) (n : ℕ) :
#print axioms natTrailingDegree_mul_X_pow
    (p * X ^ n).natTrailingDegree = p.natTrailingDegree + n := by
  apply le_antisymm
  · refine natTrailingDegree_le_of_ne_zero fun h => mt trailingCoeff_eq_zero.mp hp ?_
    rwa [trailingCoeff, ← coeff_mul_X_pow]
  · rw [natTrailingDegree_eq_support_min' fun h => hp (mul_X_pow_eq_zero h), Finset.le_min'_iff]
    intro y hy
    have key : n ≤ y := by
      rw [mem_support_iff, coeff_mul_X_pow'] at hy
      exact by_contra fun h => hy (if_neg h)
    rw [mem_support_iff, coeff_mul_X_pow', if_pos key] at hy
    exact (le_tsub_iff_right key).mp (natTrailingDegree_le_of_ne_zero hy)

theorem le_trailingDegree_mul : p.trailingDegree + q.trailingDegree ≤ (p * q).trailingDegree := by
#print axioms le_trailingDegree_mul
  refine Finset.le_min fun n hn => ?_
  rw [mem_support_iff, coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, hpq⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine
    (add_le_add (min_le (mem_support_iff.mpr (left_ne_zero_of_mul hpq)))
          (min_le (mem_support_iff.mpr (right_ne_zero_of_mul hpq)))).trans_eq ?_
  rwa [← WithTop.coe_add, WithTop.coe_eq_coe, ← mem_antidiagonal]

theorem le_natTrailingDegree_mul (h : p * q ≠ 0) :
#print axioms le_natTrailingDegree_mul
    p.natTrailingDegree + q.natTrailingDegree ≤ (p * q).natTrailingDegree := by
  have hp : p ≠ 0 := fun hp => h (by rw [hp, zero_mul])
  have hq : q ≠ 0 := fun hq => h (by rw [hq, mul_zero])
  rw [← WithTop.coe_le_coe, WithTop.coe_add, ← Nat.cast_withTop (natTrailingDegree p),
    ← Nat.cast_withTop (natTrailingDegree q), ← Nat.cast_withTop (natTrailingDegree (p * q)),
    ← trailingDegree_eq_natTrailingDegree hp, ← trailingDegree_eq_natTrailingDegree hq,
    ← trailingDegree_eq_natTrailingDegree h]
  exact le_trailingDegree_mul

theorem coeff_mul_natTrailingDegree_add_natTrailingDegree : (p * q).coeff
#print axioms coeff_mul_natTrailingDegree_add_natTrailingDegree
    (p.natTrailingDegree + q.natTrailingDegree) = p.trailingCoeff * q.trailingCoeff := by
  rw [coeff_mul]
  refine
    Finset.sum_eq_single (p.natTrailingDegree, q.natTrailingDegree) ?_ fun h =>
      (h (mem_antidiagonal.mpr rfl)).elim
  rintro ⟨i, j⟩ h₁ h₂
  rw [mem_antidiagonal] at h₁
  by_cases! hi : i < p.natTrailingDegree
  · rw [coeff_eq_zero_of_lt_natTrailingDegree hi, zero_mul]
  by_cases! hj : j < q.natTrailingDegree
  · rw [coeff_eq_zero_of_lt_natTrailingDegree hj, mul_zero]
  refine (h₂ (Prod.ext_iff.mpr ?_).symm).elim
  exact (add_eq_add_iff_eq_and_eq hi hj).mp h₁.symm

theorem trailingDegree_mul' (h : p.trailingCoeff * q.trailingCoeff ≠ 0) :
#print axioms trailingDegree_mul
    (p * q).trailingDegree = p.trailingDegree + q.trailingDegree := by
  have hp : p ≠ 0 := fun hp => h (by rw [hp, trailingCoeff_zero, zero_mul])
  have hq : q ≠ 0 := fun hq => h (by rw [hq, trailingCoeff_zero, mul_zero])
  refine le_antisymm ?_ le_trailingDegree_mul
  rw [trailingDegree_eq_natTrailingDegree hp, trailingDegree_eq_natTrailingDegree hq, ←
    ENat.coe_add]
  apply trailingDegree_le_of_ne_zero
  rwa [coeff_mul_natTrailingDegree_add_natTrailingDegree]

theorem natTrailingDegree_mul' (h : p.trailingCoeff * q.trailingCoeff ≠ 0) :
#print axioms natTrailingDegree_mul
    (p * q).natTrailingDegree = p.natTrailingDegree + q.natTrailingDegree := by
  have hp : p ≠ 0 := fun hp => h (by rw [hp, trailingCoeff_zero, zero_mul])
  have hq : q ≠ 0 := fun hq => h (by rw [hq, trailingCoeff_zero, mul_zero])
  apply natTrailingDegree_eq_of_trailingDegree_eq_some
  rw [trailingDegree_mul' h, Nat.cast_withTop (natTrailingDegree p + natTrailingDegree q),
    WithTop.coe_add, ← Nat.cast_withTop, ← Nat.cast_withTop,
    ← trailingDegree_eq_natTrailingDegree hp, ← trailingDegree_eq_natTrailingDegree hq]

theorem natTrailingDegree_mul [NoZeroDivisors R] (hp : p ≠ 0) (hq : q ≠ 0) :
#print axioms natTrailingDegree_mul
    (p * q).natTrailingDegree = p.natTrailingDegree + q.natTrailingDegree :=
  natTrailingDegree_mul'
    (mul_ne_zero (mt trailingCoeff_eq_zero.mp hp) (mt trailingCoeff_eq_zero.mp hq))

end Semiring

section NonzeroSemiring

variable [Semiring R] [Nontrivial R] {p q : R[X]}

@[simp]
theorem trailingDegree_one : trailingDegree (1 : R[X]) = (0 : ℕ∞) :=
#print axioms trailingDegree_one
  trailingDegree_C one_ne_zero

@[simp]
theorem trailingDegree_X : trailingDegree (X : R[X]) = 1 :=
#print axioms trailingDegree_X
  trailingDegree_monomial one_ne_zero

@[simp]
theorem natTrailingDegree_X : (X : R[X]).natTrailingDegree = 1 :=
#print axioms natTrailingDegree_X
  natTrailingDegree_monomial one_ne_zero

@[simp]
lemma trailingDegree_X_pow (n : ℕ) :
#print axioms trailingDegree_X_pow
    (X ^ n : R[X]).trailingDegree = n := by
  rw [X_pow_eq_monomial, trailingDegree_monomial one_ne_zero]

@[simp]
lemma natTrailingDegree_X_pow (n : ℕ) :
#print axioms natTrailingDegree_X_pow
    (X ^ n : R[X]).natTrailingDegree = n := by
  rw [X_pow_eq_monomial, natTrailingDegree_monomial one_ne_zero]

end NonzeroSemiring

section Ring

variable [Ring R]

@[simp]
theorem trailingDegree_neg (p : R[X]) : trailingDegree (-p) = trailingDegree p := by
#print axioms trailingDegree_neg
  unfold trailingDegree
  rw [support_neg]

@[simp]
theorem natTrailingDegree_neg (p : R[X]) : natTrailingDegree (-p) = natTrailingDegree p := by
#print axioms natTrailingDegree_neg
  simp [natTrailingDegree]

@[simp]
theorem natTrailingDegree_intCast (n : ℤ) : natTrailingDegree (n : R[X]) = 0 := by
#print axioms natTrailingDegree_intCast
  simp only [← C_eq_intCast, natTrailingDegree_C]

end Ring

section Semiring

variable [Semiring R]

/-- The second-lowest coefficient, or 0 for constants -/
def nextCoeffUp (p : R[X]) : R :=
  if p.natTrailingDegree = 0 then 0 else p.coeff (p.natTrailingDegree + 1)

@[simp] lemma nextCoeffUp_zero : nextCoeffUp (0 : R[X]) = 0 := by simp [nextCoeffUp]

@[simp]
theorem nextCoeffUp_C_eq_zero (c : R) : nextCoeffUp (C c) = 0 := by
#print axioms nextCoeffUp_C_eq_zero
  rw [nextCoeffUp]
  simp

theorem nextCoeffUp_of_constantCoeff_eq_zero (p : R[X]) (hp : coeff p 0 = 0) :
#print axioms nextCoeffUp_of_constantCoeff_eq_zero
    nextCoeffUp p = p.coeff (p.natTrailingDegree + 1) := by
  obtain rfl | hp₀ := eq_or_ne p 0
  · simp
  · rw [nextCoeffUp, if_neg (natTrailingDegree_ne_zero.2 ⟨hp₀, hp⟩)]

end Semiring

section Semiring

variable [Semiring R] {p q : R[X]}

theorem coeff_natTrailingDegree_eq_zero_of_trailingDegree_lt
#print axioms coeff_natTrailingDegree_eq_zero_of_trailingDegree_lt
    (h : trailingDegree p < trailingDegree q) : coeff q (natTrailingDegree p) = 0 :=
  coeff_eq_zero_of_lt_trailingDegree <| natTrailingDegree_le_trailingDegree.trans_lt h

theorem ne_zero_of_trailingDegree_lt {n : ℕ∞} (h : trailingDegree p < n) : p ≠ 0 := fun h₀ =>
#print axioms ne_zero_of_trailingDegree_lt
  h.not_ge (by simp [h₀])

lemma natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (h : constantCoeff p ≠ 0) :
#print axioms natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    p.natTrailingDegree = 0 :=
  le_antisymm (natTrailingDegree_le_of_ne_zero h) zero_le'

namespace Monic

lemma eq_X_pow_iff_natDegree_le_natTrailingDegree (h₁ : p.Monic) :
#print axioms eq_X_pow_iff_natDegree_le_natTrailingDegree
    p = X ^ p.natDegree ↔ p.natDegree ≤ p.natTrailingDegree := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · nontriviality R
    rw [h, natTrailingDegree_X_pow, ← h]
  · ext n
    rw [coeff_X_pow]
    obtain hn | rfl | hn := lt_trichotomy n p.natDegree
    · rw [if_neg hn.ne, coeff_eq_zero_of_lt_natTrailingDegree (hn.trans_le h)]
    · simpa only [if_pos rfl] using h₁.leadingCoeff
    · rw [if_neg hn.ne', coeff_eq_zero_of_natDegree_lt hn]

lemma eq_X_pow_iff_natTrailingDegree_eq_natDegree (h₁ : p.Monic) :
#print axioms eq_X_pow_iff_natTrailingDegree_eq_natDegree
    p = X ^ p.natDegree ↔ p.natTrailingDegree = p.natDegree :=
  h₁.eq_X_pow_iff_natDegree_le_natTrailingDegree.trans (natTrailingDegree_le_natDegree p).ge_iff_eq

end Monic

end Semiring

end Polynomial

#print axioms trailingDegree
#print axioms trailingDegree_lt_wf
#print axioms natTrailingDegree
#print axioms trailingCoeff
#print axioms TrailingMonic
#print axioms TrailingMonic.def
#print axioms TrailingMonic.decidable
#print axioms TrailingMonic.trailingCoeff
#print axioms trailingDegree_zero
#print axioms trailingCoeff_zero
#print axioms natTrailingDegree_zero
#print axioms trailingDegree_eq_top
#print axioms trailingDegree_eq_natTrailingDegree
#print axioms trailingDegree_eq_iff_natTrailingDegree_eq
#print axioms trailingDegree_eq_iff_natTrailingDegree_eq_of_pos
#print axioms natTrailingDegree_eq_of_trailingDegree_eq_some
#print axioms natTrailingDegree_le_trailingDegree
#print axioms natTrailingDegree_eq_of_trailingDegree_eq
#print axioms trailingDegree_le_of_ne_zero
#print axioms natTrailingDegree_le_of_ne_zero
#print axioms coeff_natTrailingDegree_ne_zero
#print axioms trailingDegree_eq_zero
#print axioms natTrailingDegree_ne_zero
#print axioms trailingDegree_ne_zero
#print axioms trailingCoeff_eq_coeff_zero
#print axioms trailingDegree_ne_of_natTrailingDegree_ne
#print axioms natTrailingDegree_le_of_trailingDegree_le
#print axioms natTrailingDegree_le_natTrailingDegree
#print axioms trailingDegree_monomial
#print axioms natTrailingDegree_monomial
#print axioms natTrailingDegree_monomial_le
#print axioms le_trailingDegree_monomial
#print axioms trailingDegree_C
#print axioms le_trailingDegree_C
#print axioms trailingDegree_one_le
#print axioms natTrailingDegree_C
#print axioms natTrailingDegree_one
#print axioms natTrailingDegree_natCast
#print axioms trailingDegree_C_mul_X_pow
#print axioms le_trailingDegree_C_mul_X_pow
#print axioms coeff_eq_zero_of_lt_trailingDegree
#print axioms coeff_eq_zero_of_lt_natTrailingDegree
#print axioms coeff_natTrailingDegree_pred_eq_zero
#print axioms le_trailingDegree_X_pow
#print axioms le_trailingDegree_X
#print axioms natTrailingDegree_X_le
#print axioms trailingCoeff_eq_zero
#print axioms trailingCoeff_nonzero_iff_nonzero
#print axioms natTrailingDegree_mem_support_of_nonzero
#print axioms natTrailingDegree_le_of_mem_supp
#print axioms natTrailingDegree_eq_support_min'
#print axioms le_natTrailingDegree
#print axioms natTrailingDegree_le_natDegree
#print axioms natTrailingDegree_mul_X_pow
#print axioms le_trailingDegree_mul
#print axioms le_natTrailingDegree_mul
#print axioms coeff_mul_natTrailingDegree_add_natTrailingDegree
#print axioms trailingDegree_mul'
#print axioms natTrailingDegree_mul'
#print axioms natTrailingDegree_mul
#print axioms trailingDegree_one
#print axioms trailingDegree_X
#print axioms natTrailingDegree_X
#print axioms trailingDegree_X_pow
#print axioms natTrailingDegree_X_pow
#print axioms trailingDegree_neg
#print axioms natTrailingDegree_neg
#print axioms natTrailingDegree_intCast
#print axioms nextCoeffUp
#print axioms nextCoeffUp_C_eq_zero
#print axioms nextCoeffUp_of_constantCoeff_eq_zero
#print axioms coeff_natTrailingDegree_eq_zero_of_trailingDegree_lt
#print axioms ne_zero_of_trailingDegree_lt
#print axioms natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
#print axioms eq_X_pow_iff_natDegree_le_natTrailingDegree
#print axioms eq_X_pow_iff_natTrailingDegree_eq_natDegree

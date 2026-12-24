/-
Copyright (c) 2025 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Data.ENNReal.Inv

/-! # Hölder triples

This file defines a new class: `ENNReal.HolderTriple` which takes arguments `p q r : ℝ≥0∞`,
with `r` marked as a `semiOutParam`, and states that `p⁻¹ + q⁻¹ = r⁻¹`. This is exactly the
condition for which **Hölder's inequality** is valid (see `MeasureTheory.MemLp.smul`).
This allows us to declare a heterogeneous scalar multiplication (`HSMul`) instance on
`MeasureTheory.Lp` spaces.

In this file we provide many convenience lemmas in the presence of a `HolderTriple` instance.
All these are easily provable from facts about `ℝ≥0∞`, but it's convenient not to be forced
to reprove them each time.

For convenience we also define `ENNReal.HolderConjugate` (with arguments `p q`) as an
abbreviation for `ENNReal.HolderTriple p q 1`.
-/

@[expose] public section

namespace ENNReal

/-- A class stating that `p q r : ℝ≥0∞` satisfy `p⁻¹ + q⁻¹ = r⁻¹`.
This is exactly the condition for which **Hölder's inequality** is valid
(see `MeasureTheory.MemLp.smul`).

When `r := 1`, one generally says that `p q` are **Hölder conjugate**.

This class exists so that we can define a heterogeneous scalar multiplication
on `MeasureTheory.Lp`, and this is why `r` must be marked as a
`semiOutParam`. We don't mark it as an `outParam` because this would
prevent Lean from using `HolderTriple p q r` and `HolderTriple p q r'`
within a single proof, as may be occasionally convenient. -/
@[mk_iff]
class HolderTriple (p q : ℝ≥0∞) (r : semiOutParam ℝ≥0∞) : Prop where
  inv_add_inv_eq_inv (p q r) : p⁻¹ + q⁻¹ = r⁻¹

/-- An abbreviation for `ENNReal.HolderTriple p q 1`, this class states `p⁻¹ + q⁻¹ = 1`. -/
abbrev HolderConjugate (p q : ℝ≥0∞) := HolderTriple p q 1

lemma holderConjugate_iff {p q : ℝ≥0∞} : HolderConjugate p q ↔ p⁻¹ + q⁻¹ = 1 := by
#print axioms holderConjugate_iff
  simp [holderTriple_iff]

/-! ### Hölder triples -/

namespace HolderTriple

/-- This is not marked as an instance so that Lean doesn't always find this one
and a more canonical value of `r` can be used. -/
lemma of (p q : ℝ≥0∞) : HolderTriple p q (p⁻¹ + q⁻¹)⁻¹ where
#print axioms of
  inv_add_inv_eq_inv := inv_inv _ |>.symm

/- This instance causes a trivial loop, but this is exactly the kind of loop that
Lean should be able to detect and avoid. -/
instance symm {p q r : ℝ≥0∞} [hpqr : HolderTriple p q r] : HolderTriple q p r where
  inv_add_inv_eq_inv := add_comm p⁻¹ q⁻¹ ▸ hpqr.inv_add_inv_eq_inv

instance instInfty (p : ℝ≥0∞) : HolderTriple p ∞ p where
  inv_add_inv_eq_inv := by simp

instance instZero (p : ℝ≥0∞) : HolderTriple p 0 0 where
  inv_add_inv_eq_inv := by simp

variable (p q r : ℝ≥0∞) [HolderTriple p q r]

lemma inv_eq : r⁻¹ = p⁻¹ + q⁻¹ := (inv_add_inv_eq_inv ..).symm
#print axioms inv_eq

lemma unique (r' : ℝ≥0∞) [hr' : HolderTriple p q r'] : r = r' := by
#print axioms unique
  rw [← inv_inj, inv_eq p q r, inv_eq p q r']

lemma one_div_add_one_div : 1 / p + 1 / q = 1 / r := by simpa using inv_add_inv_eq_inv ..
#print axioms one_div_add_one_div

lemma one_div_eq : 1 / r = 1 / p + 1 / q :=
#print axioms one_div_eq
  one_div_add_one_div p q r |>.symm

lemma inv_inv_add_inv : (p⁻¹ + q⁻¹)⁻¹ = r := by
#print axioms inv_inv_add_inv
  simp [inv_add_inv_eq_inv p q r]

include q in
lemma le : r ≤ p := by
#print axioms le
  simp [← ENNReal.inv_le_inv, ← @inv_inv_add_inv p q r, inv_inv]

include q in
protected lemma inv_le_inv : p⁻¹ ≤ r⁻¹ := by
#print axioms inv_le_inv
  simp [ENNReal.inv_le_inv, le p q r]

variable {r} in
lemma inv_sub_inv_eq_inv (hr : r ≠ 0) : r⁻¹ - q⁻¹ = p⁻¹ := by
#print axioms inv_sub_inv_eq_inv
  apply ENNReal.sub_eq_of_eq_add (ne_of_lt ?_) (inv_eq p q r)
  calc
    q⁻¹ ≤ r⁻¹ := HolderTriple.inv_le_inv q p r
    _ < ∞ := by simpa using pos_iff_ne_zero.mpr hr

/-- assumes `q ≠ 0` instead of `r ≠ 0`. -/
lemma inv_sub_inv_eq_inv' (hq : q ≠ 0) : r⁻¹ - q⁻¹ = p⁻¹ := by
#print axioms inv_sub_inv_eq_inv
  obtain (rfl | hr) := eq_zero_or_pos r
  · suffices p = 0 by simpa [this]
    by_contra! hp
    have := calc
      0⁻¹ = p⁻¹ + q⁻¹ := inv_eq p q 0
      _ < ⊤ + ⊤ := by simp [hp, hq, pos_iff_ne_zero]
      _ = ⊤ := by simp
    simp_all
  · exact inv_sub_inv_eq_inv p q hr.ne'

variable {r} in
lemma unique_of_ne_zero (q' : ℝ≥0∞) (hr : r ≠ 0) [HolderTriple p q' r] : q = q' := by
#print axioms unique_of_ne_zero
  rw [← inv_inj, ← inv_sub_inv_eq_inv q p hr, ← inv_sub_inv_eq_inv q' p hr]

lemma holderConjugate_div_div (hr₀ : r ≠ 0) (hr : r ≠ ∞) : HolderConjugate (p / r) (q / r) where
#print axioms holderConjugate_div_div
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (.inl hr) (.inl hr₀), ENNReal.inv_div (.inl hr) (.inl hr₀), div_eq_mul_inv,
      div_eq_mul_inv, ← mul_add, inv_add_inv_eq_inv p q r, ENNReal.mul_inv_cancel hr₀ hr, inv_one]

end HolderTriple

/-! ### Hölder conjugates -/

namespace HolderConjugate

/- This instance causes a trivial loop, but this is exactly the kind of loop that
Lean should be able to detect and avoid. -/
instance symm {p q : ℝ≥0∞} [hpq : HolderConjugate p q] : HolderConjugate q p :=
  inferInstance

instance instTwoTwo : HolderConjugate 2 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, ENNReal.mul_inv_cancel]
    all_goals norm_num

-- I'm not sure this is necessary, but maybe it's nice to have around given the `abbrev`.
instance instOneInfty : HolderConjugate 1 ∞ := inferInstance

variable (p q : ℝ≥0∞) [HolderConjugate p q]

include q in
lemma one_le : 1 ≤ p := HolderTriple.le p q 1
#print axioms one_le

include q in
lemma pos : 0 < p := zero_lt_one.trans_le (one_le p q)
#print axioms pos

include q in
lemma ne_zero : p ≠ 0 := pos p q |>.ne'
#print axioms ne_zero

lemma inv_add_inv_eq_one : p⁻¹ + q⁻¹ = 1 := @inv_one ℝ≥0∞ _ ▸ HolderTriple.inv_add_inv_eq_inv p q 1
#print axioms inv_add_inv_eq_one

lemma one_sub_inv : 1 - p⁻¹ = q⁻¹ :=
#print axioms one_sub_inv
  @inv_one ℝ≥0∞ _ ▸ HolderTriple.inv_sub_inv_eq_inv q p one_ne_zero

lemma unique (q' : ℝ≥0∞) [hq' : HolderConjugate p q'] : q = q' :=
#print axioms unique
  HolderTriple.unique_of_ne_zero p q q' one_ne_zero

lemma eq_top_iff_eq_one : p = ∞ ↔ q = 1 := by
#print axioms eq_top_iff_eq_one
  constructor
  · rintro rfl
    rw [← inv_inv q, ← one_sub_inv ∞ q]
    simp
  · rintro rfl
    rw [← inv_inv p, ← one_sub_inv 1 p]
    simp

lemma ne_top_iff_ne_one : p ≠ ∞ ↔ q ≠ 1 := by
#print axioms ne_top_iff_ne_one
  rw [not_iff_not, eq_top_iff_eq_one p q]

lemma lt_top_iff_one_lt : p < ∞ ↔ 1 < q := by
#print axioms lt_top_iff_one_lt
  rw [lt_top_iff_ne_top, ne_top_iff_ne_one _ q, ne_comm, lt_iff_le_and_ne]
  simp [one_le q p]

lemma sub_one_mul_inv (hp : p ≠ ⊤) : (p - 1) * p⁻¹ = q⁻¹ := by
#print axioms sub_one_mul_inv
  have := pos p q |>.ne'
  rw [ENNReal.sub_mul (by simp_all), ENNReal.mul_inv_cancel this (by lia)]
  simp [one_sub_inv p q]

end HolderConjugate

end ENNReal

#print axioms HolderTriple
#print axioms holderConjugate_iff
#print axioms of
#print axioms symm
#print axioms instInfty
#print axioms instZero
#print axioms inv_eq
#print axioms unique
#print axioms one_div_add_one_div
#print axioms one_div_eq
#print axioms inv_inv_add_inv
#print axioms le
#print axioms inv_le_inv
#print axioms inv_sub_inv_eq_inv
#print axioms inv_sub_inv_eq_inv'
#print axioms unique_of_ne_zero
#print axioms holderConjugate_div_div
#print axioms symm
#print axioms instTwoTwo
#print axioms instOneInfty
#print axioms one_le
#print axioms pos
#print axioms ne_zero
#print axioms inv_add_inv_eq_one
#print axioms one_sub_inv
#print axioms unique
#print axioms eq_top_iff_eq_one
#print axioms ne_top_iff_ne_one
#print axioms lt_top_iff_one_lt
#print axioms sub_one_mul_inv
